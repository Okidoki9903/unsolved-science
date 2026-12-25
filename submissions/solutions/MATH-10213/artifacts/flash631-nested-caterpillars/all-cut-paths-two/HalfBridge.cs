using System;
using System.Collections.Generic;
using System.Linq;

// Count/scan only half-pairs that lack an admitted direct O or exchanged-H frame.
partial class Small
{
    static int m;
    static int c;
    static int[] prefix;
    static List<int>[,,,] ordinary;
    static List<int>[,] isolated;
    static long missingLimit = 100000;

    static int Bit(int mask,int i) { return (mask>>i)&1; }

    static void FillPrefix(int mask)
    {
        prefix[0]=0;
        for (int i=0;i<c;++i) prefix[i+1]=prefix[i]+Bit(mask,i);
    }

    // The head mask is in physical letters. The center event determines the E choice.
    static bool OReady(int head,int total,int configuration,int turn)
    {
        int f=Bit(head,0), unitMove=m-turn, b=Bit(head,unitMove);
        int u=prefix[c]+f+b+(configuration==0 ? 1 : 0);
        int U=total+f+b;
        if (U>=4*m+2 || (configuration==0 && (u==0 || u==2*m+2))) return false;
        // Standard same-center e=1 admits the F-high repair; the more general
        // turned-E e=1 case is left to the other reading or the matching portfolio.
        if (u==1 && configuration==1) return true;
        if (u==1 && configuration==2) return false;
        int E=u+2*m;
        int minHigh=u+8*m+(configuration==0?3:4);
        if (u==1) minHigh=8*m+5;
        for (int i=1;i<c;++i) {
            if (i==m) continue;
            int after=i>unitMove ? 1 : 0;
            int left=prefix[i]+f+after*b;
            int gap=4*m+1-2*i;
            int low=left+gap;
            if (low<=U || (configuration==0 && low==E)) {
                int high=left+12*m+6-i-after-gap;
                if (high<=minHigh) return false;
            }
        }
        return true;
    }

    static bool HReady(int head,int total,int turn)
    {
        int f=2*Bit(head,0), unitMove=m-2-turn, b=Bit(head,unitMove);
        int u=prefix[c]+f+b;
        int finalR=8*m+3+total+f+b;
        int K=u+8*m+1;
        if (K>=finalR || u+6*m+5>=8*m+7+f) return false;
        for (int i=1;i<c-1;++i) {
            if (i==m-2) continue;
            int after=i>unitMove ? 1 : 0;
            int left=prefix[i]+f+after*b;
            int gap=4*m-1-2*i;
            if (left+gap>u+2*m-3) {
                int high=left+12*m+5-i-after-gap;
                if (high==K || high>=finalR) return false;
            }
        }
        return true;
    }

    static void Add(List<int>[,] lists,int i,int j,int item)
    {
        if (lists[i,j]==null) lists[i,j]=new List<int>();
        lists[i,j].Add(item);
    }

    static void Add(List<int>[,,,] lists,int i,int j,int a,int b,int item)
    {
        if (lists[i,j,a,b]==null) lists[i,j,a,b]=new List<int>();
        lists[i,j,a,b].Add(item);
    }

    static void BuildCatalogue()
    {
        isolated=new List<int>[c+1,2*c+2];
        ordinary=new List<int>[c+1,2*c+2,2,2];
        int wordMask=(1<<c)-1;
        for (int mask=0;mask<=wordMask;++mask) {
            // Both isolated halves end R in the chosen physical orientation.
            if (Bit(mask,c-1)==0) {
                FillPrefix(mask);
                int a=prefix[c];
                for (int b=0;b<c;++b) {
                    int total=a+b+1;
                    if (!(OReady(mask,total,0,0) || OReady(mask,total,0,1)
                          || HReady(mask,total,0) || HReady(mask,total,1))) Add(isolated,a,total,mask);
                }
            }
            int physical=wordMask^mask;
            FillPrefix(physical);
            int count=c-prefix[c];
            int own=Bit(mask,c-1);
            for (int opposite=0;opposite<=1;++opposite) {
                if (own==0 && opposite==0) continue;
                int configuration=opposite==1?1:2;
                for (int b=opposite;b<c+opposite;++b) {
                    int total=count+b+1;
                    int physicalTotal=2*c+1-total;
                    if (!(OReady(physical,physicalTotal,configuration,0)
                          || OReady(physical,physicalTotal,configuration,1)))
                        Add(ordinary,count,total,own,opposite,mask);
                }
            }
        }
    }

    static void Candidate(int a,int b)
    {
        for (int i=0;i<c;++i) {
            moves[i]=Bit(a,i)!=0;
            moves[2*c-i]=Bit(b,i)!=0;
        }
        moves[c]=true;
        foreach (int[] row in tables)
            if (Match(row,false) || Match(row,true)) return;
        ++missing;
        if (missing<=missingLimit) Console.WriteLine(new string(moves.Select(x=>x?'L':'R').ToArray()));
    }

    static long Join(List<int> a,List<int> b,bool diagonal,bool countOnly)
    {
        if (a==null || b==null) return 0;
        if (diagonal && !Object.ReferenceEquals(a,b)) throw new Exception("diagonal group mismatch");
        if (!countOnly)
            for (int i=0;i<a.Count;++i)
                for (int j=diagonal?i:0;j<b.Count;++j) Candidate(a[i],b[j]);
        return diagonal ? (long)a.Count*(a.Count+1)/2 : (long)a.Count*b.Count;
    }

    static void ReducedWords(bool countOnly)
    {
        m=(n-2)/4;
        c=2*m;
        if (m<4 || c>=25) throw new Exception("catalogue width outside bounded replay scope");
        prefix=new int[c+1];
        BuildCatalogue();
        long lone=0, repeat=0;
        for (int a=0;a<=c;++a) for (int b=a;b<=c;++b) {
            int total=a+b+1;
            lone+=Join(isolated[a,total],isolated[b,total],a==b,countOnly);
            for (int x=0;x<=1;++x) for (int y=0;y<=1;++y) {
                if (a==b && x>y) continue;
                repeat+=Join(ordinary[a,total,x,y],ordinary[b,total,y,x],a==b && x==y,countOnly);
            }
        }
        words=lone+repeat;
        Console.Error.WriteLine("isolated={0} repeated={1}",lone,repeat);
    }
}
