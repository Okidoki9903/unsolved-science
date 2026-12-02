using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;
using System.Diagnostics;

// An assigned subtree grows outwards. A row with no entirely unused physical
// triangle must be assigned to one of the currently exposed attachment sites.
static class BankSearch
{
    const int MaxOrder=20;
    static int N=14,V=29,Top=43,Hole=42,All=(1<<14)-1;
    struct Placement
    {
        public int row, block, x, y;
        public ulong mask;
        public Placement(int r,int a,int b) {row=r;block=-1;x=a;y=b;mask=(1UL<<a)|(1UL<<b);}
    }
    sealed class Bank
    {
        public Placement[,][] byAnchor=new Placement[N,Top+1][];
        public ulong[] initial=new ulong[N];
        public ulong[,] hit=new ulong[N,Top+1];
        public ulong[] extraInitial=new ulong[N];
        public ulong[,] extraHit=new ulong[N,Top+1];
        public bool hasExtra;
        public int tip;
        public Bank(int[] rows) {
            tip=rows[1];
            if(rows[0]!=Top)throw new Exception("bank order");
            for(int r=0;r<N;r++) {
                int w=rows[2*r],g=rows[2*r+1], count=0;
                var lists=Enumerable.Range(0,Top+1).Select(v=>new List<Placement>()).ToArray();
                for(int l=0;l+w<=Top;l++) foreach(int middle in new[]{l+g,l+w-g}) {
                    int h=l+w;
                    if(l==Hole||middle==Hole||h==Hole)continue;
                    if(count>=128)throw new Exception("too many placements in row");
                    ulong bit=1UL<<(count%64);
                    if(count++<64) {
                        initial[r]|=bit;hit[r,l]|=bit;hit[r,middle]|=bit;hit[r,h]|=bit;
                    } else {
                        hasExtra=true;extraInitial[r]|=bit;
                        extraHit[r,l]|=bit;extraHit[r,middle]|=bit;extraHit[r,h]|=bit;
                    }
                    lists[l].Add(new Placement(r,middle,h));
                    lists[middle].Add(new Placement(r,l,h));
                    lists[h].Add(new Placement(r,l,middle));
                }
                for(int v=0;v<=Top;v++)byAnchor[r,v]=lists[v].ToArray();
            }
        }
    }
    static int[][] graph;
    static int[] degree=new int[2*MaxOrder+1], mark=new int[2*MaxOrder+1], parent=new int[MaxOrder], first=new int[MaxOrder], second=new int[MaxOrder];
    static bool[] twin=new bool[MaxOrder];
    static ulong[,] clean=new ulong[MaxOrder+1,MaxOrder];
    static ulong[,] extraClean=new ulong[MaxOrder+1,MaxOrder];
    static int[,] incident=new int[2*MaxOrder+1,MaxOrder];
    static int[] queue=new int[MaxOrder];
    static Bank bank;
    static uint state;
    static int cap,perStart,visits,remaining,starts;
    static Placement[][] options=Enumerable.Range(0,MaxOrder+1).Select(i=>new Placement[1800]).ToArray();
    static Placement[] tmp=new Placement[1800];
    static int Rand(int lim){state^=state<<13;state^=state>>17;state^=state<<5;return (int)(state%(uint)lim);}
    static void Orient(int root) {
        for(int i=0;i<N;i++)parent[i]=-1;
        int head=0,tail=1;queue[0]=root;parent[root]=-2;
        while(head<tail) {
            int i=queue[head++];
            foreach(int v in graph[i]) {
                if(parent[i]==v)continue;
                for(int k=0;k<degree[v];k++) {
                    int j=incident[v,k];
                    if(parent[j]!=-1)continue;
                    int x=graph[j][0]==v?graph[j][1]:graph[j][0];
                    int y=graph[j][2]==v?graph[j][1]:graph[j][2];
                    if(degree[x]<degree[y]){int swap=x;x=y;y=swap;}
                    parent[j]=v;first[j]=x;second[j]=y;twin[j]=degree[x]==1&&degree[y]==1;
                    queue[tail++]=j;
                }
            }
        }
    }
    static int Append(int j,int r,ulong used,int len,int limit) {
        int anchor=mark[parent[j]];
        foreach(var p in bank.byAnchor[r,anchor]) {
            if((p.mask&used)!=0)continue;
            var q=p;q.block=j;tmp[len++]=q;
            if(len>=limit)break;
            if(!twin[j]) {q.x=p.y;q.y=p.x;tmp[len++]=q;if(len>=limit)break;}
        }
        return len;
    }
    static void Take(int depth,int len,ref int best) {
        if(len<best){Array.Copy(tmp,options[depth],len);best=len;}
    }
    static bool Place(int blocks,int rows,ulong used,int depth) {
        if(blocks==0)return true;
        if(remaining<=0||visits>=cap)return false;
        remaining--;visits++;
        int front=0,best=1600,hidden=0,free=0;
        for(int j=0;j<N;j++)if((blocks&(1<<j))!=0) {
            if(mark[parent[j]]>=0)front|=1<<j;else hidden++;
        }
        for(int r=1;r<N;r++)if((rows&(1<<r))!=0) {
            if(clean[depth,r]!=0||(bank.hasExtra&&extraClean[depth,r]!=0)){free++;continue;}
            int len=0;
            for(int j=0;j<N&&len<best;j++)if((front&(1<<j))!=0)len=Append(j,r,used,len,best);
            if(len==0)return false;
            Take(depth,len,ref best);
        }
        if(free<hidden)return false;
        for(int j=0;j<N;j++)if((front&(1<<j))!=0) {
            int len=0;
            for(int r=1;r<N&&len<best;r++)if((rows&(1<<r))!=0)len=Append(j,r,used,len,best);
            if(len==0)return false;
            Take(depth,len,ref best);
        }
        int offset=Rand(best);
        for(int i=0;i<best&&remaining>0&&visits<cap;i++) {
            var p=options[depth][(i+offset)%best];
            mark[first[p.block]]=p.x;mark[second[p.block]]=p.y;
            int newer=rows^(1<<p.row);
            for(int r=1;r<N;r++)if((newer&(1<<r))!=0) {
                clean[depth+1,r]=clean[depth,r]&~(bank.hit[r,p.x]|bank.hit[r,p.y]);
                if(bank.hasExtra)extraClean[depth+1,r]=extraClean[depth,r]&~(bank.extraHit[r,p.x]|bank.extraHit[r,p.y]);
            }
            if(Place(blocks^(1<<p.block),newer,used|p.mask,depth+1))return true;
            mark[first[p.block]]=mark[second[p.block]]=-1;
        }
        return false;
    }
    static bool Solve(List<Bank> banks,int seed) {
        visits=0;starts=0;state=seed==0?1u:(uint)seed;
        Array.Clear(degree,0,V);
        for(int j=0;j<N;j++)foreach(int x in graph[j])incident[x,degree[x]++]=j;
        while(visits<cap) {
            starts++;
            bank=banks[Rand(banks.Count)];
            int root=Rand(N);Orient(root);
            for(int j=0;j<V;j++)mark[j]=-1;
            int a=Rand(3),b=(a+1+Rand(2))%3,c=3-a-b;
            int tip=Rand(2)==0?bank.tip:Top-bank.tip;
            if(tip==Hole)continue;
            mark[graph[root][a]]=0;mark[graph[root][b]]=Top;mark[graph[root][c]]=tip;
            for(int r=1;r<N;r++) {
                clean[0,r]=bank.initial[r]&~(bank.hit[r,0]|bank.hit[r,Top]|bank.hit[r,tip]);
                if(bank.hasExtra)extraClean[0,r]=bank.extraInitial[r]&~(bank.extraHit[r,0]|bank.extraHit[r,Top]|bank.extraHit[r,tip]);
            }
            remaining=perStart;
            if(Place(All^(1<<root),All^1,1UL|(1UL<<Top)|(1UL<<tip),0))return true;
        }
        return false;
    }
    static int[] Read(string row){return Array.ConvertAll(row.Split(new[]{' '},StringSplitOptions.RemoveEmptyEntries),Int32.Parse);}
    static List<Bank> ReadBanks(string path) {
        var result=new List<Bank>();
        using(var f=new StreamReader(path)) {
            int count=int.Parse(f.ReadLine());
            for(int i=0;i<count;i++)result.Add(new Bank(Read(f.ReadLine())));
        }
        return result;
    }
    static void Batch(string[] args) {
        if(args.Length>7) {
            N=int.Parse(args[7]);
            if(N<2||N>MaxOrder)throw new ArgumentOutOfRangeException("order");
            bool hooked=N%4>=2;V=2*N+1;Top=3*N+(hooked?1:0);Hole=hooked?3*N:-1;All=(1<<N)-1;
        }
        cap=int.Parse(args[4]);perStart=int.Parse(args[5]);int seed=int.Parse(args[6]);
        var banks=ReadBanks(args[1]);
        var backup=args.Length>8?ReadBanks(args[8]):null;
        int idx=0,solved=0;long nodes=0;var watch=Stopwatch.StartNew();
        graph=Enumerable.Range(0,N).Select(i=>new int[3]).ToArray();
        if(args[0]=="pipe") {
            using(var input=new BinaryReader(Console.OpenStandardInput()))
            using(var output=new BinaryWriter(Console.OpenStandardOutput())) {
                int length;
                while((length=input.ReadInt32())!=0) {
                    byte[] packet=input.ReadBytes(checked(length*3*N));
                    if(packet.Length!=length*3*N)throw new EndOfStreamException();
                    for(int i=0;i<length;i++) {
                        for(int j=0;j<N;j++)for(int k=0;k<3;k++)graph[j][k]=packet[(i*N+j)*3+k];
                        cap=int.Parse(args[4]);perStart=int.Parse(args[5]);
                        bool ok=Solve(banks,unchecked(seed+1297*(++idx)));
                        byte pass=1;
                        if(!ok) {
                            pass=2;cap=150000;perStart=400;
                            ok=Solve(banks,unchecked(61319+1297*idx));
                        }
                        if(!ok) {
                            pass=3;cap=1200000;perStart=1600;
                            ok=Solve(banks,unchecked(99223+2017*idx));
                        }
                        if(!ok&&backup!=null) {
                            pass=4;cap=150000;perStart=400;
                            ok=Solve(backup,unchecked(6673+2609*idx));
                        }
                        output.Write(ok?pass:(byte)0);
                        for(int j=0;j<V;j++)output.Write((byte)(ok?mark[j]:255));
                    }
                    output.Flush();
                }
            }
            return;
        }
        using(var input=new BinaryReader(File.OpenRead(args[2])))
        using(var output=new BinaryWriter(new BufferedStream(new FileStream(args[3],FileMode.CreateNew),65536))) {
            while(input.BaseStream.Position<input.BaseStream.Length) {
                for(int j=0;j<N;j++)for(int k=0;k<3;k++)graph[j][k]=input.ReadByte();
                bool ok=Solve(banks,unchecked(seed+1297*(++idx)));
                if(ok)solved++;
                for(int j=0;j<V;j++)output.Write((byte)(ok?mark[j]:255));
                nodes+=visits;
            }
        }
        Console.WriteLine("{0} {1} {2} {3}",idx,solved,nodes,watch.ElapsedMilliseconds);
    }
    public static void Main(string[] args) {
        if(args[0]=="batch"||args[0]=="pipe"){Batch(args);return;}
        cap=int.Parse(args[1]);perStart=int.Parse(args[2]);
        int seed=args.Length>3?int.Parse(args[3]):71293;
        using(var f=new StreamReader(args[0])) {
            var banks=new List<Bank>();int count=int.Parse(f.ReadLine());
            for(int i=0;i<count;i++)banks.Add(new Bank(Read(f.ReadLine())));
            string line;int idx=0;var watch=new Stopwatch();
            while((line=f.ReadLine())!=null) {
                int[] row=Read(line);
                graph=Enumerable.Range(0,N).Select(j=>row.Skip(1+3*j).Take(3).ToArray()).ToArray();
                watch.Restart();bool ok=Solve(banks,seed+1297*(++idx));watch.Stop();
                Console.WriteLine("{0} {1} {2} {3} {4} {5}",idx,row[0],visits,starts,
                                  watch.Elapsed.TotalMilliseconds,ok?String.Join(" ",mark.Take(V)):"UNKNOWN");
            }
        }
    }
}
