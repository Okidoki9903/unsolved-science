using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class Bridge {
    static int s,c,n,top;
    static long stamp,tag;
    static int[] pref, lo,hi,owner;
    static long[] forbid,vis;
    static int miss;
    static int[][] schedules;
    static int[] goals;
    static bool same,prune;
    static Dictionary<int,List<int>> banks=new Dictionary<int,List<int>>();
    static long halfwords,products,literal,full;
    static ulong moves;

    static bool Flip(int i) {return ((moves>>i)&1UL)!=0;}
    static bool Aug(int i) {
        for(int h=0;h<2;h++) {
            int x=h==0?lo[i]:hi[i];
            if(x<0||x>top||forbid[x]==stamp||vis[x]==tag) continue;
            vis[x]=tag;
            if(owner[x]<0||Aug(owner[x])) { owner[x]=i;return true; }
        }
        return false;
    }
    static bool Match(int[] rows,bool rev) {
        ++stamp;
        int l=0,r=top;
        forbid[0]=forbid[top]=forbid[Flip(rev?n-2:0)?1:top-1]=stamp;
        for(int i=0;i<n;i++) {
            int width=rows[2*i],g=rows[2*i+1];
            if(i>0) {
                int change;
                if(Flip(rev?n-i-1:i-1)) change=l=r-width;
                else change=r=l+width;
                if(forbid[change]==stamp)return false;
                forbid[change]=stamp;
            }
            lo[i]=l+g;hi[i]=r-g;
        }
        for(int i=0;i<=top;i++)owner[i]=-1;
        for(int i=0;i<n;i++) { ++tag; if(!Aug(i))return false; }
        return true;
    }
    static void Score(ulong w) {
        moves=w;
        ++literal;
        foreach(var tab in schedules) if(Match(tab,false)||Match(tab,true))return;
        ++miss;
        if(miss<=500)Console.WriteLine("unmatched "+w);
    }
    static int B(int m,int i){return (m>>i)&1;}
    static int Profile(int m,int count) {
        return 8*count+B(m,0)+2*B(m,c-2)+4*B(m,c-3);
    }
    static int P(int i,bool comp) {return comp?i-pref[i]:pref[i];}
    static bool O(int m,int total,int turn) {
        // The opposite center is normalized to L, so O uses complemented letters.
        int f=1-B(m,0),b=1-B(m,s-turn),u=c-pref[c]+f+b+(same?0:1),U=2*c-total+f+b+(same?0:1);
        int lowK=2*s-1+2*f,K=lowK>U?lowK:10*s-3+2*f;
        if(U>=4*s-1||u==1||u==2||(lowK<=U&&(K<=u+8*s-2||K>=u+10*s-4)))return true;
        for(int i=2;i<c;i++)if(i!=s) {
            int l=i-pref[i]+f+(i>s?b:0), low=l+4*s-1-2*i, high=l+8*s-2+i-(i>s?1:0);
            if((low<=U||low==K)&&(high<=u+8*s-2||high==K))return true;
        }
        return false;
    }
    static bool Bang(int m,int total,int bits,int turn) {
        int f=B(m,0),b=B(m,s-turn),v=pref[c]+2*f+b,last=(same?0:1)^(bits&1),next=(same?0:1)^((bits>>1)&1);
        int r=8*s+total-2*(1-f)-(1-b)-(1-next)-2*(1-last),ct=r-(2*s-3),bb=8*s-1+3*f;
        bool flip=bb==ct&&last==1;
        int[] marks={v+6*s-(same?1:0),v+6*s+1,v+6*s-5,v+6*s-6+2*next,ct,flip?4*s-4+3*f:bb};
        if(!flip&&bb>=r)return true;
        for(int j=1;j<marks.Length;j++)for(int k=0;k<j;k++)if(marks[j]==marks[k])return true;
        for(int i=2;i<2*s-2;i++)if(i!=s) {
            int l=pref[i]+2*f+(i>s?b:0),h=l+8*s-1+i-(i>s?1:0);
            if(l+4*s-3-2*i>v+2*s-5&&(h>=r||Array.IndexOf(marks,h)>=0))return true;
        }
        return false;
    }
    static bool Neighbor(int m,int total,int bits,int turn) {
        bool comp=((bits>>1)&1)==(same?0:1);
        int xor=comp?1:0,h=c+1,f=B(m,0)^xor,b=B(m,s-turn)^xor;
        int pre=comp?h-pref[c]-1:pref[c]+1;
        int v=pre+2*f+b,K=v+8*s-4,first=8*s-3+3*f,N=2*c;
        int lateNext=((same?0:1)^((bits>>2)&1))^xor;
        int r=v+10*s-5-(N-h-1-((comp?N-total:total)-pre-1))-(1-lateNext);
        if(v+6*s-2>=first||first>=K||K>=r) return true;
        for(int i=2;i<c;i++)if(i!=s) {
            int l=P(i,comp)+2*f+(i>s?b:0),hig=l+8*s-3+i-(i>s?1:0);
            if(l+4*s-1-2*i>v+2*s-4&&(hig>=r||hig==K))return true;
        }
        return false;
    }
    static void Half(int pos,int m,int run,int last) {
        int count=pref[pos];
        if(count>goals[0]||count+c-pos<goals[0])return;
        int a=goals[0], lateCount=c-goals[1], totalCount=a+lateCount;
        if(prune && !same && a<=2*s-4 && lateCount>=5) {
            bool possible=false;
            for(int p=Math.Max(2,(totalCount-4)/2);p<s;p++) {
                int cap=pos>=p?pref[p]:Math.Min(a,count+p-pos);
                if(totalCount-cap<=p+5 && 2*p+a-cap<=2*s+1) {possible=true;break;}
            }
            if(!possible)return;
        }
        if(pos==c) {
            if(last!=(same?1:0))return;
            ++halfwords;
            int profile=Profile(m,count),op=goals[1],total=count+(same?op:c-op);
            if(!O(m,total,0)||!O(m,total,1))return;
            for(int bits=0;bits<8;bits++) {
                if(!Bang(m,total,bits,0)||!Bang(m,total,bits,1)
                    ||!Neighbor(m,total,bits,0)||!Neighbor(m,total,bits,1))continue;
                int key=1024*profile+8*op+bits;
                List<int> value;
                if(!banks.TryGetValue(key,out value))banks.Add(key,value=new List<int>());
                value.Add(m);
            }
            return;
        }
        for(int b=0;b<2;b++) {
            if((pos==c-1&&b!=(same?1:0)))continue;
            pref[pos+1]=count+b;
            Half(pos+1,m|(b<<pos),b==last?run+1:1,b);
        }
    }
    static ulong Assemble(int x,int y) {
        ulong w=(uint)x;
        for(int j=0;j<c;j++) if(B(y,j)==(same?1:0))w|=1UL<<(2*c-1-j);
        return w;
    }
    static void Whole(int p,ulong w,int run,int last) {
        if(p==n-1){++full;Score(w);return;}
        for(int b=0;b<2;b++) if(b!=last||run<3)
            Whole(p+1,w|((ulong)b<<p),b==last?run+1:1,b);
    }
    static void Main(string[] args) {
        s=int.Parse(args[0]);c=2*s-1;n=4*s-1;top=3*n+1;
        pref=new int[c+1];lo=new int[n];hi=new int[n];forbid=new long[top+1];
        owner=new int[top+1];vis=new long[top+1];
        schedules=File.ReadAllLines(args[1]).Select(line=>line.Split(' ').Select(int.Parse).ToArray()).ToArray();
        if(args.Length==2) Whole(1,0,1,0);
        else {
            same=Array.IndexOf(args,"same")>=0;
            prune=Array.IndexOf(args,"prune")>=0;
            foreach(string pair in args[2].Split(';')) {
                goals=pair.Split(',').Select(int.Parse).ToArray();
                Half(0,0,0,-1);
            }
            foreach(var f in banks) {
                int a=f.Key/1024,b=f.Key%1024;
                if(a>b)continue;
                List<int> other;
                if(!banks.TryGetValue(1024*b+a,out other))continue;
                products+=(long)f.Value.Count*other.Count;
                if(Array.IndexOf(args,"dry")>=0)continue;
                foreach(int x in f.Value)foreach(int y in other) {
                    if(a==b&&x>y)continue;

                    Score(Assemble(x,y));
                }
            }
        }
        Console.WriteLine("s={0} half_visits={1} compatible_pairs={2} graphs={3} misses={4}",
                           s,halfwords,products,literal,miss);
    }
}
