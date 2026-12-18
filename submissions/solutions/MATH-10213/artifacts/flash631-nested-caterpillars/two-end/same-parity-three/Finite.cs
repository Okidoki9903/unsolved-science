using System;
using System.IO;
using System.Linq;

class Finite {
    static int n, top, budget;
    static int[][] tables;
    static bool[] word, used, cycle;
    static int[] parent, lo, hi;
    static long total, missing;

    static int Find(int x) {
        while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
        return x;
    }

    // Each row joins its two allowed private labels by an edge. A forced
    // label gives a loop. A component can give every edge a distinct endpoint
    // exactly when it contains at most one cycle.
    static bool Fits(int[] rows, bool reverse) {
        Array.Clear(used,0,used.Length);
        Array.Clear(cycle,0,cycle.Length);
        int l=0, r=top;
        used[0]=used[top]=used[word[reverse?n-2:0] ? 1:top-1]=true;
        for (int i=0;i<n;++i) {
            int w=rows[2*i], g=rows[2*i+1];
            if (i>0) {
                int mark;
                if (word[reverse?n-i-1:i-1]) mark=l=r-w; else mark=r=l+w;
                if (used[mark]) return false;
                used[mark]=true;
            }
            lo[i]=l+g; hi[i]=r-g;
        }
        for (int x=0;x<=top;++x) parent[x]=x;
        for (int i=0;i<n;++i) {
            int a=lo[i], b=hi[i];
            bool x=a>=0 && a<=top && !used[a], y=b>=0 && b<=top && !used[b];
            if (!x && !y) return false;
            a=Find(x?a:b); b=y?Find(b):a;
            if (a==b) { if(cycle[a]) return false; cycle[a]=true; }
            else { if(cycle[a] && cycle[b]) return false; parent[b]=a; cycle[a]|=cycle[b]; }
        }
        return true;
    }

    static void Visit(int pos,int repeats) {
        if (repeats>budget) return;
        if (pos==word.Length) {
            ++total;
            foreach(int[] rows in tables) if(Fits(rows,false) || Fits(rows,true)) return;
            ++missing;
            if(missing<=10) Console.WriteLine(new string(word.Select(b=>b?'L':'R').ToArray()));
            return;
        }
        if(pos==0 || word[pos-1]) { word[pos]=false; Visit(pos+1,repeats); }
        word[pos]=true; Visit(pos+1,repeats+(pos>0 && word[pos-1]?1:0));
    }

    static void Main(string[] args) {
        tables=File.ReadAllLines(args[0]).Select(l=>l.Split(' ').Select(int.Parse).ToArray()).ToArray();
        n=tables[0].Length/2; top=3*n+1; budget=int.Parse(args[1]);
        lo=new int[n]; hi=new int[n]; word=new bool[n-1];
        used=new bool[top+1]; cycle=new bool[top+1]; parent=new int[top+1];
        Visit(0,0);
        Console.WriteLine("{0} {1} {2} {3}",n,budget,total,missing);
        if(missing>0) Environment.ExitCode=1;
    }
}
