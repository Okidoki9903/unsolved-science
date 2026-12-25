using System;
using System.Collections.Generic;
using System.IO;
using System.Numerics;
using System.Text.Json;

public static class Plateau {
    public sealed class Data {
        public int n {get;set;} = 42;
        public int cap {get;set;} = 16;
        public int[] pos {get;set;} public int[] neg {get;set;}
        public int[] lag_pos {get;set;} public int[] lag_neg {get;set;}
        public int scale {get;set;} public int leaf {get;set;}
        public int moment_min {get;set;} public int moment_max {get;set;}
    }
    sealed class Check {
        public Data row;
        int N => row.n;
        int L => 2*N;
        int T => row.cap;
        UInt128 Mask => (UInt128.One<<L)-1;
        public bool control;
        public long profiles,consistent,affine,balanced,survived;
        public List<string> witnesses=new List<string>();
        int[] p=new int[64];

        int Positive(UInt128 a,int d) => (int)UInt128.PopCount((a>>d)&(Mask^a));
        UInt128 Expand(ulong left) {
            UInt128 a=left;
            while(left!=0) {
                int i=BitOperations.TrailingZeroCount(left);
                a|=UInt128.One<<(L-1-i);
                left&=left-1;
            }
            return a;
        }
        public void Walk(int i,int cost,int moment,ulong plus,ulong minus) {
            if(i==N) {
                int h=Math.Abs(moment);
                int mismatches=BitOperations.PopCount(plus|minus);
                if(h<row.moment_min || h>row.moment_max || (mismatches&1)!=(N&1))return;
                Solve(cost,plus,minus,mismatches);
                return;
            }
            for(int delta=-1;delta<=1;delta++) {
                int v=p[i]+delta, nextCost=cost+Math.Abs(v)*(v>0?row.pos[i]:row.neg[i]);
                if(nextCost>row.scale)continue;
                p[i+1]=v;
                Walk(i+1,nextCost,moment+(i+1==N?1:2)*v,
                     plus|(delta==1?1ul<<i:0),minus|(delta==-1?1ul<<i:0));
            }
        }
        void Solve(int spent,ulong plus,ulong minus,int mismatches) {
            profiles++;
            ulong free=((1ul<<N)-1)^(plus|minus);
            UInt128 fixedBits=plus|(Expand(minus)^minus);
            ulong[] rows=new ulong[N];
            ulong rhs=1ul<<N;
            bool Add(ulong a) {
                ulong coefficients=a&(rhs-1);
                while(coefficients!=0) {
                    int j=BitOperations.TrailingZeroCount(coefficients);
                    if(rows[j]==0){rows[j]=a;return true;}
                    a^=rows[j];coefficients=a&(rhs-1);
                }
                return a==0;
            }
            int need=(N-mismatches)/2;
            if(!Add(free|((need&1)!=0?rhs:0)))return;
            int remaining=row.scale-spent;
            var equal=new List<(int,int)>();
            for(int d=1;d<L;d++) {
                if(row.lag_pos[d-1]+row.lag_neg[d-1]<=remaining)continue;
                int imbalance=p[Math.Min(d,L-d)];
                int cap=Math.Min(T,L-d)-Math.Max(0,imbalance);
                equal.Add((d,cap));
                int zero=Positive(fixedBits,d)&1;
                ulong equation=(cap&1)!=zero?rhs:0;
                for(ulong bits=free;bits!=0;bits&=bits-1) {
                    int j=BitOperations.TrailingZeroCount(bits);
                    UInt128 twin=(UInt128.One<<j)|(UInt128.One<<(L-1-j));
                    if ((Positive(fixedBits^twin,d)&1)!=zero)equation|=1ul<<j;
                }
                if(!Add(equation))return;
            }
            consistent++;
            ulong Substitute(ulong fixedFree,bool constants) {
                ulong x=fixedFree;
                for(int j=N-1;j>=0;j--) if(rows[j]!=0) {
                    int parity=BitOperations.PopCount((rows[j]&(rhs-1))&x)&1;
                    if(constants && (rows[j]&rhs)!=0)parity^=1;
                    if(parity!=0)x|=1ul<<j;
                }
                return x;
            }
            var basis=new List<ulong>();
            for(int j=0;j<N;j++)if((free&(1ul<<j))!=0 && rows[j]==0)
                basis.Add(Substitute(1ul<<j,false));
            int dim=basis.Count;
            affine+=1L<<dim;
            ulong left=Substitute(0,true);
            UInt128 candidate=fixedBits|Expand(left);
            UInt128[] change=basis.ConvertAll(Expand).ToArray();
            for(long k=0;k<(1L<<dim);k++) {
                if(k!=0) {
                    int v=BitOperations.TrailingZeroCount((ulong)k);
                    left^=basis[v];candidate^=change[v];
                }
                if(BitOperations.PopCount(left)!=need)continue;
                balanced++;
                bool ok=true;
                foreach(var (d,count) in equal)if(Positive(candidate,d)!=count){ok=false;break;}
                if(!ok)continue;
                UInt128 b=Mask^candidate;
                for(int d=1;d<L;d++)
                    if(Positive(candidate,d)>T || (int)UInt128.PopCount((b>>d)&candidate)>T) {ok=false;break;}
                if(!ok)continue;
                survived++;
                if(control || witnesses.Count<4)witnesses.Add(candidate.ToString("X"));
            }
        }
    }
    public static string Run(string file,bool control) {
        var answers=new List<object>();
        foreach(Data row in JsonSerializer.Deserialize<Data[]>(File.ReadAllText(file))) {
            if(row.n<1 || row.n>63 || row.cap<1 || row.pos.Length!=row.n ||
               row.neg.Length!=row.n || row.lag_pos.Length!=2*row.n-1 ||
               row.lag_neg.Length!=2*row.n-1 || row.scale<=0)
                throw new InvalidDataException("Invalid finite path coefficients");
            var c=new Check{row=row,control=control};
            c.Walk(0,0,0,0,0);
            answers.Add(new{row.leaf,c.profiles,c.consistent,c.affine,c.balanced,c.survived,c.witnesses});
        }
        return JsonSerializer.Serialize(answers);
    }
}
