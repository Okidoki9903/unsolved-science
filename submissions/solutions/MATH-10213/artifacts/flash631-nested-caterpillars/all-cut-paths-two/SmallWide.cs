using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Enumerate move words up to complement and reversal; choose private marks by matching.
partial class Small
{
    static int n, length, top;
    static long stamp, attempt;
    static int[][] tables;
    static long[] fixedAt, assignedAt, visited;
    static int[] assignedTo, low, high;
    static long words, missing;
    static bool[] moves;

    static bool Augment(int row)
    {
        for (int choice = 0; choice < 2; ++choice) {
            int x = choice == 0 ? low[row] : high[row];
            if (x < 0 || x > top || fixedAt[x] == stamp || visited[x] == attempt) continue;
            visited[x] = attempt;
            if (assignedAt[x] != stamp || Augment(assignedTo[x])) {
                assignedTo[x] = row;
                assignedAt[x] = stamp;
                return true;
            }
        }
        return false;
    }

    static bool Match(int[] table, bool reverse)
    {
        ++stamp;
        int l = 0, r = top;
        fixedAt[0] = fixedAt[top] = stamp;
        if (top==3*n+1)
            fixedAt[moves[reverse ? length-1 : 0] ? 1 : top-1] = stamp;
        for (int i=0; i<n; ++i) {
            if (i>0) {
                bool left = moves[reverse ? length-i : i-1];
                int width = table[2*i];
                int mark;
                if (left) mark = l = r-width;
                else mark = r = l+width;
                if (fixedAt[mark] == stamp) return false;
                fixedAt[mark] = stamp;
            }
            int gap = table[2*i+1];
            low[i] = l+gap;
            high[i] = r-gap;
        }
        for (int i=0; i<n; ++i) {
            ++attempt;
            if (!Augment(i)) return false;
        }
        return true;
    }

    static void Check()
    {
        // The first letter is fixed to R. Compare the forward word with
        // its reverse after interchanging L and R if needed.
        bool flip = moves[length-1];
        for (int i=0; i<length; ++i) {
            bool x=moves[i], y=moves[length-1-i]^flip;
            if (x!=y) { if (x) return; break; }
        }
        ++words;
        foreach (int[] row in tables)
            if (Match(row,false) || Match(row,true)) return;
        ++missing;
        if (missing<=10000) Console.WriteLine(new string(moves.Select(x=>x?'L':'R').ToArray()));
    }

    static void Words(int pos)
    {
        if (pos==length) { Check(); return; }
        for (int value=0; value<2; ++value) {
            bool left=value!=0;
            moves[pos]=left;
            Words(pos+1);
        }
    }

    static void Main(string[] args)
    {
        tables=File.ReadAllLines(args[0]).Select(x=>x.Split(' ').Select(int.Parse).ToArray()).ToArray();
        n=tables[0].Length/2; length=n-1; top=tables[0][0];
        if(top!=3*n+(n%4>=2?1:0)) throw new Exception("wrong label maximum");
        foreach (int[] row in tables) {
            var differences=new List<int>();
            if(row.Length!=2*n || row[0]!=top) throw new Exception("row dimensions");
            for(int i=0;i<n;i++) {
                int w=row[2*i],g=row[2*i+1];
                if(i>0 && row[2*i-2]<=w)throw new Exception("duplicate or unordered widths");
                differences.AddRange(new[]{w,Math.Abs(g),w-g});
            }
            if(!differences.OrderBy(x=>x).SequenceEqual(Enumerable.Range(1,3*n-1).Concat(new[]{top})))
                throw new Exception("edge inventory");
            if(!Enumerable.Range(0,n).Select(i=>Math.Abs(row[2*i+1])).OrderBy(x=>x)
                    .SequenceEqual(Enumerable.Range(1,n)))
                throw new Exception("Skolem gaps");
        }
        fixedAt=new long[top+1]; assignedAt=new long[top+1]; assignedTo=new int[top+1];
        visited=new long[top+1]; low=new int[n]; high=new int[n]; moves=new bool[length];
        if (args.Length>1 && args[1]=="advanced") AdvancedWords(false);
        else if (args.Length>1 && args[1]=="half") ReducedWords(false);
        else Words(1);
        Console.WriteLine("n={0} shapes={1} unmatched={2}",n,words,missing);
    }
}
