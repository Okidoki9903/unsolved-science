using System;
using System.Collections.Generic;

// Optional stronger prefilter. It keeps completion-independent alternatives only.
partial class Small
{
    static int AlternateIndex(int mask)
    {
        int count=0;
        for (int j=0;j<c;++j) {
            count+=Bit(mask,c-1-j);
            if (2*j-count==c-1) return j;
        }
        return c;
    }

    static int RejectedAlternate(int mask,int total,int turn)
    {
        int f=2*Bit(mask,0), unitMove=m-2-turn, b=Bit(mask,unitMove);
        int u=prefix[c]+f+b;
        int finalR=8*m+3+total+f+b;
        int cap=(1<<(m+1))-1;
        if (u+6*m+5>=8*m+7+f) return cap;
        int rejected=0;
        for (int i=1;i<c-1;++i) {
            if (i==m-2) continue;
            int after=i>unitMove?1:0;
            int left=prefix[i]+f+after*b, gap=4*m-1-2*i;
            if (left+gap<=u+2*m-3) continue;
            int high=left+12*m+5-i-after-gap;
            if (high>=finalR) return cap;
            int diff=high-u-4*m-2;
            if (diff%3==0 && diff/3>=m && diff/3<c) rejected|=1<<(diff/3-m);
        }
        return rejected;
    }

    static bool OriginalHiltonReady(int mask,int total,int turn)
    {
        int f=1-Bit(mask,0), unitMove=m-1-turn, b=1-Bit(mask,unitMove);
        int u=c-prefix[c]+f+b;
        int finalL=2*c+1-total+f+b;
        int J=u+8*m+5;
        bool highA=2*m+3<=finalL;
        int A=highA?10*m+4:2*m+3;
        if (highA && A<=J) return false;
        for (int i=1;i<c;++i) {
            if (i==m-1) continue;
            int after=i>unitMove?1:0;
            int left=i-prefix[i]+f+after*b, gap=4*m+1-2*i;
            int low=left+gap, high=left+12*m+6-i-after-gap;
            if ((low<=finalL || low==A) && (high<=J || high==A)) return false;
        }
        return true;
    }

    static SortedDictionary<int,List<int>> IsolatedTypes(List<int> group,int total)
    {
        var result=new SortedDictionary<int,List<int>>();
        if (group==null) return result;
        foreach (int mask in group) {
            FillPrefix(mask);
            if (OriginalHiltonReady(mask,total,0) || OriginalHiltonReady(mask,total,1)) continue;
            int index=AlternateIndex(mask)-m;
            if (index<0 || index>m) throw new Exception("alternate index out of range");
            int rejected=RejectedAlternate(mask,total,0)&RejectedAlternate(mask,total,1);
            int type=(index<<(m+1))|rejected;
            List<int> list;
            if (!result.TryGetValue(type,out list)) result[type]=list=new List<int>();
            list.Add(mask);
        }
        return result;
    }

    static long JoinIsolated(List<int> a,List<int> b,int total,bool diagonal,bool countOnly)
    {
        var first=IsolatedTypes(a,total);
        var second=diagonal?first:IsolatedTypes(b,total);
        int cap=(1<<(m+1))-1;
        long count=0;
        foreach (var x in first) foreach (var y in second) {
            if (diagonal && x.Key>y.Key) continue;
            int own=x.Key>>(m+1), opposite=y.Key>>(m+1);
            if (((x.Key&cap)&(1<<opposite))==0 || ((y.Key&cap)&(1<<own))==0) continue;
            count+=Join(x.Value,y.Value,diagonal && x.Key==y.Key,countOnly);
        }
        return count;
    }

    static bool LateReserve(int mark,int u,int extent)
    {
        int diff=u+10*m+2-mark;
        return diff>=3 && diff%3==0 && diff/3<=extent;
    }

    static int CentralCapacity(int mask,int oldTotal,int turn,bool lowK=false)
    {
        int f=2*Bit(mask,0), unitMove=m-2-turn, b=Bit(mask,unitMove);
        int u=prefix[c]+f+b, K=u+(lowK?4*m+1:8*m+1);
        int extent=lowK?Math.Min(m,oldTotal-c+prefix[c]):0;
        int finalR=8*m+3+2*c+1-oldTotal+f+b;
        if (K>=finalR || u+6*m+5>=8*m+7+f) return 0;
        var fixedHighs=new HashSet<int>();
        var alternatives=new Dictionary<int,int>();
        for (int i=1;i<c-1;++i) {
            if (i==m-2) continue;
            int after=i>unitMove?1:0;
            int left=prefix[i]+f+after*b, gap=4*m-1-2*i;
            int low=left+gap, high=left+12*m+5-i-after-gap;
            if (low>u+2*m-3) {
                if (high>=finalR || high==K || LateReserve(high,u,extent)) return 0;
                fixedHighs.Add(high);
            } else alternatives[low]=high;
        }
        var choices=new Dictionary<int,int>();
        for (int z=m+3;z<c;++z) {
            int donorLow=u+4*m+2-2*z, donorHigh=u+8*m+5-z;
            if (donorHigh>=finalR || fixedHighs.Contains(donorHigh) || LateReserve(donorHigh,u,extent)) continue;
            int alternate;
            if (!alternatives.TryGetValue(donorLow,out alternate)) alternate=-1;
            if (alternate>=finalR || alternate==K || alternate==donorHigh ||
                    LateReserve(alternate,u,extent)) continue;
            choices[donorHigh]=alternate;
        }
        var neighbors=new Dictionary<int,HashSet<int>>();
        foreach (int high in choices.Keys) neighbors[high]=new HashSet<int>();
        foreach (var candidate in choices) if (choices.ContainsKey(candidate.Value)) {
            neighbors[candidate.Key].Add(candidate.Value);
            neighbors[candidate.Value].Add(candidate.Key);
        }
        int capacity=0;
        var visited=new HashSet<int>();
        foreach (int seed in choices.Keys) {
            if (!visited.Add(seed)) continue;
            var stack=new Stack<int>();
            stack.Push(seed);
            int component=0;
            bool cycle=true;
            while (stack.Count>0) {
                int a=stack.Pop();
                ++component;
                int deg=neighbors[a].Count;
                if (deg>2) throw new Exception("excess donor conflict degree");
                cycle&=deg==2;
                foreach (int v in neighbors[a]) if (visited.Add(v)) stack.Push(v);
            }
            capacity+=(component+(cycle?0:1))/2;
        }
        return capacity;
    }

    static SortedDictionary<int,List<int>> RepeatedTypes(List<int> group,int total)
    {
        var result=new SortedDictionary<int,List<int>>();
        int all=(1<<c)-1;
        foreach (int mask in group) {
            int run=0;
            while (run<c && Bit(mask,c-1-run)==1) ++run;
            int capacity=0;
            if (run>0) {
                int physical=mask^all;
                FillPrefix(physical);
                capacity=Math.Max(CentralCapacity(physical,total,0),CentralCapacity(physical,total,1));
                if (m>=12 && capacity<m-3)
                    capacity=Math.Max(capacity,Math.Max(CentralCapacity(physical,total,0,true),
                                                        CentralCapacity(physical,total,1,true)));
            }
            int type=(run<<8)|capacity;
            List<int> list;
            if (!result.TryGetValue(type,out list)) result[type]=list=new List<int>();
            list.Add(mask);
        }
        return result;
    }

    static long JoinRepeated(List<int> a,List<int> b,int total,bool diagonal,bool countOnly)
    {
        var first=RepeatedTypes(a,total);
        var second=diagonal?first:RepeatedTypes(b,total);
        long count=0;
        foreach (var x in first) foreach (var y in second) {
            if (diagonal && x.Key>y.Key) continue;
            if ((x.Key&255)>=(y.Key>>8)+1 || (y.Key&255)>=(x.Key>>8)+1) continue;
            count+=Join(x.Value,y.Value,diagonal && x.Key==y.Key,countOnly);
        }
        return count;
    }

    static void AdvancedWords(bool countOnly)
    {
        m=(n-2)/4;
        c=2*m;
        if (m<4 || c>=25) throw new Exception("advanced catalogue width outside replay scope");
        prefix=new int[c+1];
        BuildCatalogue();
        long lone=0, repeat=0;
        for (int a=0;a<=c;++a) for (int b=a;b<=c;++b) {
            int total=a+b+1;
            if (isolated[a,total]!=null && isolated[b,total]!=null)
                lone+=JoinIsolated(isolated[a,total],isolated[b,total],total,a==b,countOnly);
            for (int x=0;x<=1;++x) for (int y=0;y<=1;++y) {
                if (a==b && x>y) continue;
                var first=ordinary[a,total,x,y];
                var second=ordinary[b,total,y,x];
                if (first==null || second==null) continue;
                repeat+=JoinRepeated(first,second,total,a==b && x==y,countOnly);
            }
        }
        words=lone+repeat;
        Console.Error.WriteLine("isolated={0} repeated={1}",lone,repeat);
    }
}
