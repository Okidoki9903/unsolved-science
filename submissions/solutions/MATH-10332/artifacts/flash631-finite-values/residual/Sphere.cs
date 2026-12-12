using System;
using System.Collections.Generic;
using System.IO;
using System.Numerics;
using System.Text.Json;

public static class Sphere {
    public sealed class Data {
        public int n{get;set;} public int cap{get;set;} public int Q{get;set;}
        public int moment{get;set;} public int momentMin{get;set;} public int qshift{get;set;}
        public long[][] e{get;set;} public long[][] o{get;set;}
        public int[] pos{get;set;} public int[] neg{get;set;} public int[] lag{get;set;}
    }
    sealed class Scan {
        public Data c; public int prefix; public long limit; public bool collect;
        public long nodes,profiles,consistent,affine,balanced,forcedRows;
        public List<string> hits=new List<string>();
        public long[] prefixBranches=new long[4];
        int n=>c.n; int L=>2*n;
        UInt128 mask=>(UInt128.One<<L)-1;
        public int[] p; public long[] E,O;
        UInt128 Mirror(ulong x) {
            UInt128 ans=0;
            for(;x!=0;x&=x-1) ans|=UInt128.One<<(L-1-BitOperations.TrailingZeroCount(x));
            return ans;
        }
        long Charge(long x) => (long)(((Int128)x*x)>>c.qshift);
        void Change(long[][] matrix,long[] sums,int j,int sign) {
            if(sign!=0) for(int a=j+1;a<sums.Length;a++) sums[a]+=sign*matrix[a][j];
        }
        public void Walk(int i,long cost,int moment,ulong plus,ulong minus,ulong fixedOne,ulong fixedZero) {
            if(nodes>=limit || (!collect && hits.Count>0))return;
            nodes++;
            if(i==n) {
                if(-moment<c.momentMin || -moment>c.moment || ((BitOperations.PopCount(plus|minus)^n)&1)!=0)return;
                profiles++;
                Solve(cost,plus,minus,fixedOne,fixedZero);
                return;
            }
            for(int y=-1;y<=1;y++) {
                int val=p[i]+y;
                long next=cost+Math.Abs(val)*(long)(val>=0?c.pos[i]:c.neg[i])
                    +Charge(O[i+1]+y*c.o[i+1][i+1]);
                if(next>c.Q)continue;
                p[i+1]=val;
                Change(c.o,O,i+1,y);
                ulong bit=1ul<<i;
                int ar=moment+(i+1==n?1:2)*val;
                if(i>=prefix) Walk(i+1,next,ar,plus|(y==1?bit:0),minus|(y==-1?bit:0),fixedOne,fixedZero);
                else for(int e=y==0?-1:0;e<=1;e+=2) {
                    // Reflection followed by complementation negates every e and preserves every y.
                    if(e==-1 && (fixedOne|fixedZero)==0)continue;
                    long extra=Charge(E[i]+e*c.e[i][i]);
                    if(next+extra>c.Q)continue;
                    prefixBranches[y<0?0:y>0?1:e<0?2:3]++;
                    Change(c.e,E,i,e);
                    Walk(i+1,next+extra,ar,plus|(y==1?bit:0),minus|(y==-1?bit:0),
                         fixedOne|(e==1?bit:0),fixedZero|(e==-1?bit:0));
                    Change(c.e,E,i,-e);
                }
                Change(c.o,O,i+1,-y);
            }
        }
        void Solve(long cost,ulong plus,ulong minus,ulong fixedOne,ulong fixedZero) {
            ulong diff=plus|minus, free=((1ul<<n)-1)&~(diff|fixedOne|fixedZero);
            int need=(n-BitOperations.PopCount(diff))/2-BitOperations.PopCount(fixedOne);
            if(need<0 || need>BitOperations.PopCount(free))return;
            UInt128 initial=plus|fixedOne|Mirror(minus|fixedOne), err=diff|Mirror(diff);
            ulong[] piv=new ulong[n]; ulong rhs=1ul<<n;
            bool Add(ulong row) {
                while((row&(rhs-1))!=0) {
                    int j=BitOperations.TrailingZeroCount(row);
                    if(piv[j]==0) {piv[j]=row;return true;} row^=piv[j];
                }
                return row==0;
            }
            if(!Add(free|((need&1)!=0?rhs:0)))return;
            for(int d=1;d<L;d++) {
                if(c.lag[d-1]<=c.Q-cost)continue;
                forcedRows++;
                int h=Math.Min(d,L-d);
                int want=Math.Min(c.cap,L-d)-Math.Max(0,p[h]);
                ulong term=((d&1)!=0?1ul<<((L-1-d)/2):0ul);
                ulong coeff=free&((ulong)((err>>d)^(err<<d))^((1ul<<h)-1)^term);
                int parity=(int)UInt128.PopCount((initial>>d)&(mask^initial))^want;
                if(!Add(coeff|((parity&1)!=0?rhs:0ul)))return;
            }
            consistent++;
            ulong Sub(ulong x,bool affineFlag) {
                for(int j=n-1;j>=0;j--)if(piv[j]!=0) {
                    int b=BitOperations.PopCount(piv[j]&x)&1;
                    if(affineFlag && (piv[j]&rhs)!=0)b^=1;
                    if(b!=0)x|=1ul<<j;
                }
                return x;
            }
            var basis=new List<ulong>();
            for(int j=0;j<n;j++)if((free&(1ul<<j))!=0 && piv[j]==0)basis.Add(Sub(1ul<<j,false));
            long size=1L<<basis.Count; affine+=size;
            ulong left=Sub(0,true); UInt128 a=initial|left|Mirror(left);
            var change=basis.ConvertAll(b=>(UInt128)b|Mirror(b));
            for(long k=0;k<size;k++) {
                if(k!=0) {int z=BitOperations.TrailingZeroCount(k); left^=basis[z]; a^=change[z];}
                if(BitOperations.PopCount(left)!=need)continue;
                balanced++;
                bool good=true; UInt128 b=mask^a;
                for(int d=1;d<L && good;d++)
                    good=(int)UInt128.PopCount((a>>d)&b)<=c.cap && (int)UInt128.PopCount((b>>d)&a)<=c.cap;
                if(good) {hits.Add(a.ToString("X"));if(!collect)return;}
            }
        }
        public void Start() {
            p=new int[n+1]; E=new long[n-1]; O=new long[n+1];
            for(int j=0;j<=n;j++)O[j]=c.o[j][0];
            Walk(0,Charge(O[0]),0,0,0,0,0);
        }
    }
    public static string Run(string file,int prefix,long limit,bool collect=false) {
        var s=new Scan{c=JsonSerializer.Deserialize<Data>(File.ReadAllText(file)),prefix=prefix,limit=limit,collect=collect};
        if(s.c.n<1 || s.c.n>63 || prefix<0 || prefix>s.c.n-1)throw new ArgumentException("invalid size");
        s.Start();
        return JsonSerializer.Serialize(new{s.nodes,s.profiles,s.consistent,s.affine,s.balanced,s.forcedRows,s.hits,s.prefixBranches,
            complete=s.nodes<limit && (collect || s.hits.Count==0)});
    }
}
