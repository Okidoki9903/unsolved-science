using System;
using System.IO;
using System.Collections.Generic;

class Check {
    static int n,top,clock;
    static int[][] tables;
    static int[] lo,hi,blocked,owner,seen;
    static int token;
    static bool[] w;
    static bool Aug(int i) {
        for(int q=0;q<2;q++) {
            int v=q==0?lo[i]:hi[i];
            if(v<0||v>top||blocked[v]==clock||seen[v]==token)continue;
            seen[v]=token;
            if(owner[v]<0||Aug(owner[v])){owner[v]=i;return true;}
        }
        return false;
    }
    static bool Match(int[] tab,bool rev,bool comp) {
        int a=0,b=top;
        ++clock;
        bool first=w[rev?n-2:0]^comp;
        blocked[top]=blocked[0]=blocked[first?1:top-1]=clock;
        for(int i=0;i<n;i++) {
            int W=tab[2*i],g=tab[2*i+1];
            if(i>0) {
                int change=(w[rev?n-1-i:i-1]^comp)?(a=b-W):(b=a+W);
                if(blocked[change]==clock)return false;
                blocked[change]=clock;
            }
            if(g<0){bool left=w[rev?n-1-i:i-1]^comp;lo[i]=hi[i]=left?a-1:b+1;}else{lo[i]=a+g;hi[i]=b-g;}
        }
        for(int i=0;i<n;i++) if(blocked[lo[i]]==clock&&blocked[hi[i]]==clock)return false;
        for(int i=0;i<=top;i++)owner[i]=-1;
        for(int i=0;i<n;i++) {
            ++token;if(token==int.MaxValue){Array.Clear(seen,0,seen.Length);token=1;}
            if(!Aug(i))return false;
        }
        return true;
    }
    static bool Terminal(int[] tab,bool rev,bool comp,int pos) {
        bool side=w[rev?n-2-pos:pos]^comp;
        if((w[rev?n-3-pos:pos+1]^comp)!=side)return false;
        int a=0,b=top,hub=0;
        ++clock;bool first=w[rev?n-2:0]^comp;
        blocked[top]=blocked[0]=blocked[first?1:top-1]=clock;
        for(int i=0;i<n-1;i++) {
            int W=tab[2*i],g=tab[2*i+1];
            if(i>0) {
                int at=i-1+(i-1>=pos?1:0);
                int step=(w[rev?n-2-at:at]^comp)?(a=b-W):(b=a+W);
                if(blocked[step]==clock)return false;
                blocked[step]=clock;
            }
            if(i==pos)hub=side?b:a;
            lo[i]=a+g;hi[i]=b-g;
        }
        int width=tab[2*n-2],gap=tab[2*n-1],v1,v2;
        for(int which=0;which<6;which++) {
            switch(which){
                case 0:v1=hub-width;v2=hub-width+gap;break;
                case 1:v1=hub+width-gap;v2=hub+width;break;
                case 2:v1=hub-width;v2=hub-gap;break;
                case 3:v1=hub+gap;v2=hub+width;break;
                case 4:v1=hub-gap;v2=hub+width-gap;break;
                default:v1=hub-width+gap;v2=hub+gap;break;
            }
            if(v1<0||v2>top||blocked[v1]==clock||blocked[v2]==clock)continue;
            blocked[v1]=blocked[v2]=clock;
            for(int i=0;i<=top;i++)owner[i]=-1;
            bool ok=true;
            for(int i=0;i<n-1;i++){++token;if(token==int.MaxValue){Array.Clear(seen,0,seen.Length);token=1;}if(!Aug(i)){ok=false;break;}}
            if(ok)return true;
            blocked[v1]=blocked[v2]=0;
        }
        return false;
    }
    static bool Repair() {
        foreach(var t in tables) {
            if(t[2*n-2]!=(n+1)/4*5||t[2*n-1]!=1||Array.IndexOf(t,-1)>=0)continue;
            for(int pos=0;pos<n-2;pos++)for(int j=0;j<4;j++)
                if(Terminal(t,(j&1)!=0,(j&2)!=0,pos))return true;
        }
        return false;
    }
    static string[][] ReadBank(StreamReader rd) {
        int count=int.Parse(rd.ReadLine());var bank=new string[count][];
        for(int i=0;i<count;i++)bank[i]=rd.ReadLine().Split(' ');
        return bank;
    }
    static string Text(){return string.Concat(Array.ConvertAll(w,v=>v?"L":"R"));}
    static void Fill(string t,ref int i,bool rc) {
        for (int k=0;k<t.Length;k++)w[i++]=(t[rc?t.Length-1-k:k]=='L')^rc;
    }
    static Dictionary<int,List<string[]>> Group(string[][] words) {
        var grouped=new Dictionary<int,List<string[]>>();
        foreach(var word in words) {
            int key=word.Length==2?0:int.Parse(word[2]);
            if(!grouped.ContainsKey(key))grouped[key]=new List<string[]>();
            grouped[key].Add(word);
        }
        return grouped;
    }
    static void Main(string[] args) {
        using(var rd=File.OpenText(args[0])) {
            int s=int.Parse(rd.ReadLine());n=4*s-1;top=3*n+1;w=new bool[n-1];
            var lhs=ReadBank(rd);var rhs=ReadBank(rd);
            var jobs=new List<int[]>();var A=Group(lhs);var B=Group(rhs);
            if(args.Length>1 && args[1]=="groups") {
                int jobCount=int.Parse(rd.ReadLine());
                for(int j=0;j<jobCount;j++)jobs.Add(Array.ConvertAll(rd.ReadLine().Split(' '),int.Parse));
            } else jobs.Add(new[]{0,0});
            bool mirror=args.Length>1 && args[1]=="mirror";
            if(mirror) {
                if(lhs.Length!=rhs.Length)throw new Exception("unequal bank sizes");
                for(int i=0;i<lhs.Length;i++)if(lhs[i][0]!=rhs[i][0] || lhs[i][1]!=rhs[i][1])throw new Exception("unequal bank entries");
            }
            tables=new int[int.Parse(rd.ReadLine())][];
            for(int i=0;i<tables.Length;i++)tables[i]=Array.ConvertAll(rd.ReadLine().Split(' '),int.Parse);
            lo=new int[n];hi=new int[n];blocked=new int[top+1];owner=new int[top+1];seen=new int[top+1];
            long passed=0,missed=0,repairs=0;
            foreach(var job in jobs){
                var left=A[job[0]];var right=B[job[1]];
                for(int ia=0;ia<left.Count;ia++)for(int ib=mirror?ia:0;ib<right.Count;ib++){
                var a=left[ia];var b=right[ib];
                int k=0;Fill(a[0],ref k,false);Fill(b[1],ref k,true);Fill(a[1],ref k,false);Fill(b[0],ref k,true);
                if(k!=w.Length)throw new Exception("word length");
                bool good=false;
                foreach(var t in tables){if(Match(t,false,false)||Match(t,true,true)||Match(t,false,true)||Match(t,true,false)){good=true;break;}}
                if(!good && Repair()){good=true;repairs++;} if(good){passed++;continue;}
                missed++;
                if(missed<=5)Console.WriteLine("unmatched "+Text());
            }
            }
            Console.WriteLine("s={0} banks={1},{2} labeled={3} unmatched={4} terminal={5}",s,lhs.Length,rhs.Length,passed,missed,repairs);
        }
    }
}
