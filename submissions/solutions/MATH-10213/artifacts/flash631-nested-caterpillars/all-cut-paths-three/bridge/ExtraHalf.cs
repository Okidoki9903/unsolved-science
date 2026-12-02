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
    static bool genericTurns=false;static int[][] extra;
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
            if(g<0&&!genericTurns){bool left=w[rev?n-1-i:i-1]^comp;lo[i]=hi[i]=left?a-1:b+1;}else{lo[i]=a+g;hi[i]=b-g;}
        }
        for(int i=0;i<n;i++) if((lo[i]<0||lo[i]>top||blocked[lo[i]]==clock)&&(hi[i]<0||hi[i]>top||blocked[hi[i]]==clock))return false;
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
            if(restrictPlacement>=0 && which!=restrictPlacement)continue;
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

    public static void Setup(int S,string file) {
        n=4*S-1;top=3*n+1;w=new bool[n-1];lo=new int[n];hi=new int[n];blocked=new int[top+1];owner=new int[top+1];seen=new int[top+1];
        var rows=File.ReadAllLines(file);tables=new int[rows.Length][];
        for(int i=0;i<rows.Length;i++)tables[i]=Array.ConvertAll(rows[i].Split(' '),int.Parse);
    }
    static int restrictPlacement=-1;
    public static bool Single(ulong a,ulong b,int c,int[] row,int pos){
        for(int i=0;i<c;i++){w[i]=((a>>i)&1UL)!=0;w[2*c-i-1]=((b>>i)&1UL)==0;}
        if(row.Length==4*c+2)return Match(row,false,false);
        if(pos<0)return false;
        restrictPlacement=row[4*c+3];bool answer=Terminal(row,false,false,pos);restrictPlacement=-1;return answer;
    }
    public static void Load(string f){extra=Array.ConvertAll(File.ReadAllLines(f),v=>Array.ConvertAll(v.Split(' '),int.Parse));}
    public static int Full(ulong a,ulong b,int c){
        for(int i=0;i<c;i++){w[i]=((a>>i)&1UL)!=0;w[2*c-i-1]=((b>>i)&1UL)==0;}
        foreach(var table in tables)if(Match(table,false,false)||Match(table,true,true)||Match(table,true,false)||Match(table,false,true))return 1;
        if(Repair())return 2;genericTurns=true;foreach(var t in extra){if(Match(t,false,false)||Match(t,true,true)){genericTurns=false;return 3;}}genericTurns=false;return 0;
    }
}

class Half {
    static int s,c;
    static bool same=false;
    static int[] pref;
    static int[] role,opp;
    static List<ulong>[,] current;
    static long enumerated;
    static int B(ulong m,int i){return (int)((m>>i)&1UL);}
    static int Profile(ulong m,int count) {
        return 8*count+B(m,0)+2*B(m,c-2)+4*B(m,c-3);
    }
    static int P(int i,bool comp) {return comp?i-pref[i]:pref[i];}
    static bool O(ulong m,int total,int turn) {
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
    static bool Bang(ulong m,int total,int bits,int turn) {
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
    static bool Neighbor(ulong m,int total,int bits,int turn) {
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

    class DS {
        public int[] pa,cyc;
        public DS(int k){pa=new int[k];cyc=new int[k];for(int i=0;i<k;i++)pa[i]=i;}
        public int Find(int x){while(pa[x]!=x){pa[x]=pa[pa[x]];x=pa[x];}return x;}
        public bool Edge(int a,int b){int i=Find(a),j=Find(b);if(i==j){if(cyc[i]>0)return false;cyc[i]=1;return true;}
            if(cyc[i]+cyc[j]>1)return false;pa[j]=i;cyc[i]+=cyc[j];return true;}
    }
    class Local {
        public ulong word;public short[] typ;
        public Local(ulong w,short[] x){word=w;typ=x;}
    }
    class Reduced {
        public List<ulong> words=new List<ulong>();
        public int[] edges;public bool dead;
    }

    static bool IsCap(int[] row){return row.Length>4*c+2;}
    static int Pivot(ulong m,int role){
        bool left=(role&1)==0;int stored=-1,start=0;
        while(start<c){
            int fi=B(m,start),end=start+1;while(end<c&&B(m,end)==fi)end++;
            if(end-start>=2&&((fi!=0)==left)){if(role<2)return start;stored=start;}
            start=end;
        }
        return stored;
    }
    static int Seam(ulong m,int[] row){
        bool cap=IsCap(row);int p=cap?Pivot(m,row[4*c+2]):-1;if(cap&&p<0)return -1;
        int l=0;for(int i=1;i<=c-(cap?1:0);i++){
            int raw=i-1+(cap&&i-1>=p?1:0);
            if(B(m,raw)!=0)l+=row[2*(i-1)]-row[2*i];
        }return l;
    }
    static Local LocalPart(ulong m,int[] row,bool front,int from,int first,int[] universal,bool[] active){
        if(from<0)return new Local(m,null);
        bool cap=IsCap(row);int mid=c-(cap?1:0),p0=front&&cap?Pivot(m,row[4*c+2]):-1,hub=-1;
        if(front&&cap&&p0<0)return new Local(m,null);
        int nvert=12*s-1,seam=from+row[2*mid],hole=first==1?1:nvert-2;
        bool[] rail=new bool[nvert],uses=new bool[nvert];int[] p=new int[c+1],q=new int[c+1];
        int l=front?0:from,r=front?nvert-1:seam,start=front?0:mid+1,stop=front?mid:2*c-(cap?1:0);
        for(int i=start;i<=stop;i++){
            int step=0,g=row[2*i+1],W=row[2*i];
            if(i!=0){step=front?B(m,i-1+(cap&&i-1>=p0?1:0)):1-B(m,2*c-i-(cap?1:0));if(step==1)l=r-W;else r=l+W;}
            if(l<0||r>=nvert||l==hole||r==hole)return new Local(m,null);
            rail[l]=rail[r]=true;if(front&&cap&&i==p0)hub=B(m,i)==1?r:l;
            if(g<0){p[i-start]=q[i-start]=step==1?l-1:r+1;}
            else{p[i-start]=l+g;q[i-start]=r-g;}
        }

        if(front&&cap){
            int W=row[4*c],g=row[4*c+1],one,two;
            switch(row[4*c+3]){
                case 0:one=hub-W;two=hub-W+g;break;
                case 1:one=hub+W-g;two=hub+W;break;
                case 2:one=hub-W;two=hub-g;break;
                case 3:one=hub+g;two=hub+W;break;
                case 4:one=hub-g;two=hub+W-g;break;
                default:one=hub-W+g;two=hub+g;break;
            }
            if(one<0||two>=nvert||one==hole||two==hole||rail[one]||rail[two])return new Local(m,null);
            rail[one]=rail[two]=true;
        }
        DS ds=new DS(nvert);
        for(int i=0;i<nvert;i++)if(rail[i]&&i!=seam){if(universal!=null&&universal[i]!=0)return new Local(m,null);ds.Edge(i,i);uses[i]=true;}
        for(int i=start;i<=stop;i++){
            int x=p[i-start],y=q[i-start];
            bool okx=x>=0&&x<nvert&&x!=hole&&!rail[x]&&(universal==null||universal[x]==0);
            bool oky=y>=0&&y<nvert&&y!=hole&&!rail[y]&&(universal==null||universal[y]==0);
            if(!okx&&!oky)return new Local(m,null);
            if(!okx)x=y;if(!oky)y=x;
            if(!ds.Edge(x,y))return new Local(m,null);
            uses[x]=uses[y]=true;
        }
        var typ=new short[nvert];
        for(int i=0;i<nvert;i++)if(uses[i]){int rep=ds.Find(i);typ[i]=(short)(ds.cyc[rep]>0?-1:rep+1);if(active!=null)active[i]=true;}
        return new Local(m,typ);
    }
    static int[] Certain(List<Local> bank,int k){
        var res=new int[k];for(int i=0;i<k;i++)res[i]=1;
        foreach(var z in bank)if(z.typ!=null)for(int i=0;i<k;i++)if(z.typ[i]!=-1)res[i]=0;
        return res;
    }
    static List<Reduced> Reduce(List<Local> bank,bool[] shared){
        int k=shared.Length;var dict=new Dictionary<string,Reduced>();
        foreach(var x in bank){
            bool dead=x.typ==null;var edges=new List<int>();
            if(!dead){
                var first=new int[k+1];for(int i=0;i<k;i++)if(shared[i]){
                    int t=x.typ[i];if(t==-1)edges.Add(i*k+i);else if(t>0){
                        if(first[t]==0)first[t]=i+1;else edges.Add((first[t]-1)*k+i);
                    }
                }
            }
            var chars=new char[2*edges.Count+1];chars[0]=(char)(dead?1:0);
            for(int i=0;i<edges.Count;i++){chars[2*i+1]=(char)(edges[i]/k);chars[2*i+2]=(char)(edges[i]%k);}
            string key=new string(chars);Reduced g;
            if(!dict.TryGetValue(key,out g)){g=new Reduced();g.dead=dead;g.edges=edges.ToArray();dict.Add(key,g);}
            g.words.Add(x.word);
        }
        return new List<Reduced>(dict.Values);
    }
    static bool Fits(Reduced a,Reduced b,int k){
        if(a.dead||b.dead)return false;var ds=new DS(k);
        foreach(var v in a.edges)if(!ds.Edge(v/k,v%k))return false;
        foreach(var v in b.edges)if(!ds.Edge(v/k,v%k))return false;
        return true;
    }
    static Tuple<List<Reduced>,List<Reduced>> Kernel(List<ulong> A,List<ulong> B0,int[] row,int from,int first){
        int k=12*s-1;var x=new List<Local>();var y=new List<Local>();
        var ax=new bool[k];var ay=new bool[k];
        foreach(var w in A)x.Add(LocalPart(w,row,true,from,first,null,ax));
        foreach(var w in B0)y.Add(LocalPart(w,row,false,from,first,null,ay));
        // Every viable partner owns each guaranteed label. Rebuild the
        // opposite component graph with those labels unavailable. Each forced
        // label has a unique owner unless the entire rectangle is infeasible.
        var fx=Certain(x,k);var fy=Certain(y,k);
        bool impossible=false;for(int i=0;i<k;i++)if(fx[i]!=0&&fy[i]!=0)impossible=true;
        if(impossible){var gx=new Reduced();gx.dead=true;gx.words=A;var gy=new Reduced();gy.dead=true;gy.words=B0;return Tuple.Create(new List<Reduced>{gx},new List<Reduced>{gy});}
        x.Clear();y.Clear();Array.Clear(ax,0,k);Array.Clear(ay,0,k);
        foreach(var w in A)x.Add(LocalPart(w,row,true,from,first,fy,ax));
        foreach(var w in B0)y.Add(LocalPart(w,row,false,from,first,fx,ay));
        bool[] shared=new bool[k];for(int i=0;i<k;i++)shared[i]=ax[i]&&ay[i];
        return Tuple.Create(Reduce(x,shared),Reduce(y,shared));
    }

    class Filter {
        public int[] index;
        public ulong[][] remaining;
    }
    static bool allSolved;
    static long kernelPairs,largestKernel,timeLimitSkip,memorySkip;
    static long residualCount,literalMiss,literalDonors,visitedPairs;
    static long extraWins=0;
    static Dictionary<string,List<ulong>> SplitSeams(List<ulong> words,int[][] rows){
        var d=new Dictionary<string,List<ulong>>();
        foreach(var w in words){var data=new char[rows.Length];for(int i=0;i<rows.Length;i++)data[i]=(char)(1+Seam(w,rows[i]));var key=new string(data);List<ulong> val;if(!d.TryGetValue(key,out val))d[key]=val=new List<ulong>();val.Add(w);}
        return d;
    }
    static Filter Make(List<ulong> a,List<ulong> b,int[] row,bool rev,int first,
                       Dictionary<ulong,int> ia,Dictionary<ulong,int> ib,int classCap,ref long mem){
        var front=rev?b:a;var tail=rev?a:b;
        var pp=Kernel(front,tail,row,Seam(front[0],row),first);
        var x=rev?pp.Item2:pp.Item1;var y=rev?pp.Item1:pp.Item2;
        long cls=(long)x.Count*y.Count;kernelPairs+=cls;largestKernel=Math.Max(largestKernel,cls);
        if(cls>classCap){timeLimitSkip++;return null;}
        int buckets=(b.Count+63)/64;long used=(long)x.Count*buckets*8;
        if(used+mem>112000000){memorySkip++;return null;}
        var f=new Filter();f.index=new int[a.Count];f.remaining=new ulong[x.Count][];
        var bIndices=new int[y.Count][];for(int j=0;j<y.Count;j++){bIndices[j]=new int[y[j].words.Count];for(int k=0;k<bIndices[j].Length;k++)bIndices[j][k]=ib[y[j].words[k]];}
        bool works=false,fail=false;
        for(int i=0;i<x.Count;i++){
            var v=new ulong[buckets];f.remaining[i]=v;foreach(var w in x[i].words)f.index[ia[w]]=i;
            for(int j=0;j<y.Count;j++){
                if(Fits(x[i],y[j],12*s-1)){works=true;continue;} fail=true;
                foreach(int k in bIndices[j])v[k>>6]|=1UL<<(k&63);
            }
        }
        if(!fail){allSolved=true;return null;}
        if(!works)return null;
        mem+=used;return f;
    }
    static void Rectangle(List<ulong> a,List<ulong> b,int[][] rows,int firstA,int firstB,long cap,int classCap){
        visitedPairs+=(long)a.Count*b.Count;
        var ia=new Dictionary<ulong,int>();var ib=new Dictionary<ulong,int>();
        for(int i=0;i<a.Count;i++)ia[a[i]]=i;for(int i=0;i<b.Count;i++)ib[b[i]]=i;
        var filters=new List<Filter>();allSolved=false;long memory=0;
        for(int j=0;j<rows.Length;j++)for(int rev=0;rev<2;rev++){
            var f=Make(a,b,rows[j],rev!=0,rev==0?firstA:firstB,ia,ib,classCap,ref memory);
            if(allSolved)return;if(f!=null)filters.Add(f);
        }
        int count=(b.Count+63)/64;var keep=new ulong[count];
        for(int i=0;i<a.Count;i++) {
            for(int k=0;k<count;k++)keep[k]=~0UL;
            if((b.Count&63)!=0)keep[count-1]=(1UL<<(b.Count&63))-1;
            foreach(var f in filters){var v=f.remaining[f.index[i]];for(int k=0;k<count;k++)keep[k]&=v[k];}
            for(int k=0;k<count;k++){
                ulong bits=keep[k];while(bits!=0){ulong take=bits&(~bits+1);bits^=take;residualCount++;
                    if(residualCount>cap)continue;
                    int j=(k<<6)+BitIndex(take);int val=Check.Full(a[i],b[j],c);
                    if(val<1){literalMiss++;if(literalMiss<3)Console.WriteLine("unmatched {0} {1}",a[i],b[j]);}
                    if(val==2)literalDonors++;if(val==3)extraWins++;
                }
            }
        }
    }
    static int BitIndex(ulong power){
        int i=0;if((power&0xffffffffUL)==0){i+=32;power>>=32;}
        if((power&65535)==0){i+=16;power>>=16;}if((power&255)==0){i+=8;power>>=8;}
        if((power&15)==0){i+=4;power>>=4;}if((power&3)==0){i+=2;power>>=2;}
        return i+((power&1)==0?1:0);
    }

    static void Inspect(ulong m) {
        int j=role[0],x=role[1],y=role[2],f=role[3],otherF=opp[3];
        int delta=y-j-x-(opp[2]-opp[0]-opp[1]),total=c+delta;
        int g=B(m,s);if(y>2*j+1-g || delta>f+1-g || !O(m,total,0)||!O(m,total,1))return;
        int key=f+2*B(m,c-2)+4*B(m,c-3);
        for(int other=otherF;other<8;other+=2) {
            int e=(other>>1)&1,margin=3-g+e+2*otherF-delta-2*j-x;
            if(margin<0 || (otherF!=0&&(margin==1||margin==2)))continue;
            if(!Bang(m,total,other,0)||!Bang(m,total,other,1)||!Neighbor(m,total,other,0)||!Neighbor(m,total,other,1))continue;
            if(current[key,other]==null)current[key,other]=new List<ulong>();
            current[key,other].Add(m);
        }
    }
    static void Enum(int pos,int left,ulong m) {
        int p=s-role[0],x=role[1],y=role[2],goal=p-x+y;
        if(pos<=p && (left>p-x||left+p-pos<p-x))return;
        if(pos>p && (left>goal || left+Math.Max(0,c-1-pos)<goal))return;
        if(pos==c){enumerated++;Inspect(m);return;}
        int low=pos==0?role[3]:0,high=pos==0?role[3]:pos==c-1?0:1;
        for(int b=low;b<=high;b++){pref[pos+1]=left+b;Enum(pos+1,left+b,b!=0?m|(1UL<<pos):m);}
    }
    static List<ulong>[,] Do(int[] a,int[] b) {
        role=a;opp=b;current=new List<ulong>[8,8];Enum(0,0,0);return current;
    }
    static long Count(List<ulong> x){return x==null?0:x.Count;}
    static void Control(string[] args){
        s=int.Parse(args[0]);c=2*s-1;Check.Setup(s,args[1]);
        var all=Array.ConvertAll(File.ReadAllLines(args[1]),v=>Array.ConvertAll(v.Split(' '),int.Parse));
        var variants=new List<int[]>(all);int[] dr=null;
        foreach(var row in all)if(row[4*c]==5*s&&row[4*c+1]==1&&Array.IndexOf(row,-1)<0){dr=row;break;}
        if(dr==null)throw new Exception("missing direct O");
        foreach(int role in new[]{0,1,2,3})foreach(int placement in ((role&1)==0?new[]{0,2,5}:new[]{1,3,4})){
            var row=new int[dr.Length+2];Array.Copy(dr,row,dr.Length);row[dr.Length]=role;row[dr.Length+1]=placement;variants.Add(row);
        }
        all=variants.ToArray();
        var rng=new Random(12300+s);long pass=0,fail=0,sum=0;
        for(int pat=0;pat<3;pat++)for(int f=0;f<2;f++){
            var left=new List<ulong>();var right=new List<ulong>();
            for(int rep=0;rep<20;rep++){
                ulong u=0,v=0;for(int i=0;i<c-1;i++){
                    bool bias=i<s-1; bool l=pat==0?rng.Next(2)==0:(rng.Next(pat==1?5:10)==0)^bias;
                    bool r=pat==0?rng.Next(2)==0:(rng.Next(pat==1?5:10)==0)^bias;
                    if(i==0)l=f!=0;
                    if(l)u|=1UL<<i;if(r)v|=1UL<<i;
                }if(!left.Contains(u))left.Add(u);if(!right.Contains(v))right.Add(v);
            }
            foreach(var row in all){
                var groups=new Dictionary<int,List<ulong>>();foreach(var w in left){int z=Seam(w,row);List<ulong> g;if(!groups.TryGetValue(z,out g))groups[z]=g=new List<ulong>();g.Add(w);}
                foreach(var g in groups){var pair=Kernel(g.Value,right,row,g.Key,f);
                    foreach(var A in pair.Item1)foreach(var B0 in pair.Item2){
                        bool actual=Fits(A,B0,12*s-1);
                        foreach(var u in A.words)foreach(var v in B0.words){
                            bool expected=Check.Single(u,v,c,row,IsCap(row)?Pivot(u,row[4*c+2]):-1);
                            if(actual!=expected)throw new Exception("kernel mismatch "+u+" "+v+" "+actual+" "+expected);
                            if(actual)pass++;else fail++;sum++;
                        }
                    }
                }
            }
        }
        Console.WriteLine("s={0} literal matches={1} misses={2} agreement={3}",s,pass,fail,sum);
    }
    static void Main(string[] args) {
        if(args.Length==2){Control(args);return;}
        s=int.Parse(args[0]);c=2*s-1;if(c>63)throw new Exception("half-width");
        var a=Array.ConvertAll(args[1].Split(','),int.Parse);var b=Array.ConvertAll(args[2].Split(','),int.Parse);
        pref=new int[c+1];long cap=long.Parse(args[3]);Check.Setup(s,args[4]);Check.Load(args[6]);
        var A=Do(a,b);var Bk=args[1]==args[2]?A:Do(b,a);long pairs=0;
        for(int i=0;i<8;i++)for(int k=0;k<8;k++)pairs+=Count(A[i,k])*Count(Bk[k,i]);

        var all=Array.ConvertAll(File.ReadAllLines(args[4]),v=>Array.ConvertAll(v.Split(' '),int.Parse));

        int classCap=int.Parse(args[5]);
        var variants=new List<int[]>(all);int[] dr=null;
        foreach(var row in all)if(row[4*c]==5*s&&row[4*c+1]==1&&Array.IndexOf(row,-1)<0){dr=row;break;}
        if(dr==null)throw new Exception("missing direct O");
        foreach(int role in new[]{0,1,2,3})foreach(int placement in ((role&1)==0?new[]{0,2,5}:new[]{1,3,4})){
            var row=new int[dr.Length+2];Array.Copy(dr,row,dr.Length);row[dr.Length]=role;row[dr.Length+1]=placement;variants.Add(row);
        }
        all=variants.ToArray();
        for(int ix=0;ix<8;ix++)for(int iy=0;iy<8;iy++)if(A[ix,iy]!=null&&Bk[iy,ix]!=null){
            var xs=SplitSeams(A[ix,iy],all);var ys=SplitSeams(Bk[iy,ix],all);
            foreach(var x in xs.Values)foreach(var y in ys.Values)Rectangle(x,y,all,ix&1,iy&1,cap,classCap);
        }
        if(pairs!=visitedPairs)throw new Exception("rectangle count");
        Console.WriteLine("halves={0} pairs={1} kernel={2} largest={3} residual={4} untested={5} misses={6} donors={7} classSkips={8} memorySkips={9} turned={10}",enumerated,pairs,kernelPairs,largestKernel,residualCount,Math.Max(0,residualCount-cap),literalMiss,literalDonors,timeLimitSkip,memorySkip,extraWins);


    }
}
