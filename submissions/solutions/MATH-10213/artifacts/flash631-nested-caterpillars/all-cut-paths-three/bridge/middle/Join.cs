using System;
using System.IO;
using System.Collections.Generic;

class Check {
    static int n,top,clock;
    static int[][] tables;
    static int[] lo,hi,blocked,owner,seen;
    static int token;
    static void NextClock(){
        if(clock==int.MaxValue){Array.Clear(blocked,0,blocked.Length);clock=0;}
        clock++;
    }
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
        NextClock();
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
        NextClock();bool first=w[rev?n-2:0]^comp;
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
    public static void Setup(int S,string file) {
        n=4*S-1;top=3*n+1;w=new bool[n-1];lo=new int[n];hi=new int[n];blocked=new int[top+1];owner=new int[top+1];seen=new int[top+1];
        var rows=File.ReadAllLines(file);tables=new int[rows.Length][];
        for(int i=0;i<rows.Length;i++)tables[i]=Array.ConvertAll(rows[i].Split(' '),int.Parse);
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
        for(int i=2;i<c;i++)if(i!=s&&(piece==0?i<=divide:i>divide)) {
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
        for(int i=2;i<2*s-2;i++)if(i!=s&&(piece==0?i<=divide:i>divide)) {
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
        for(int i=2;i<c;i++)if(i!=s&&(piece==0?i<=divide:i>divide)) {
            int l=P(i,comp)+2*f+(i>s?b:0),hig=l+8*s-3+i-(i>s?1:0);
            if(l+4*s-1-2*i>v+2*s-4&&(hig>=r||hig==K))return true;
        }
        return false;
    }

    class Prod {public List<ulong> x,y;public Prod(List<ulong> a,List<ulong> b){x=a;y=b;}}
    static int piece,divide;
    static void Choose(int next,int end,int rem,ulong val,bool put,List<ulong> outlist){
        if(rem==0){outlist.Add(val);return;}
        for(int i=next;i<=end-rem;i++)Choose(i+1,end,rem-1,put?val|(1UL<<i):val&~(1UL<<i),put,outlist);
    }
    static int HalfMask(ulong m,int total,int other){
        return (O(m,total,0)?1:0)|(O(m,total,1)?2:0)|(Bang(m,total,other,0)?4:0)|
            (Bang(m,total,other,1)?8:0)|(Neighbor(m,total,other,0)?16:0)|(Neighbor(m,total,other,1)?32:0);
    }
    static List<Prod>[,] Sparse(int[] l,int[] r){
        int j=l[0],x=l[1],y=l[2],f=l[3],p=s-j;
        if(p<2||p>s-1||s>c-3||f<0||f>1||x<1-f||x>p-1+(1-f)||y<0||y>c-1-p)throw new Exception("invalid four-piece shape");
        int a=p-x+y,delta=y-j-x-(r[2]-r[0]-r[1]),total=c+delta;
        divide=p;var outs=new List<ulong>();var ins=new List<ulong>();
        ulong baseMask=(1UL<<p)-1;if(f==0)baseMask&=~1UL;
        Choose(1,p,x-(1-f),baseMask,false,outs);Choose(p,c-1,y,0,true,ins);
        enumerated+=(long)outs.Count*ins.Count;
        var answer=new List<Prod>[8,8];var outer=new List<ulong>[4,8,64];
        piece=0;foreach(ulong w in outs){
            int pl=0;pref[0]=0;for(int i=0;i<p;i++){pl+=B(w,i);pref[i+1]=pl;}pref[c]=a;
            for(int g=0;g<4;g++){
                ulong dummy=w|((ulong)(g&1)<<s)|((ulong)(g>>1)<<(s-1));
                for(int other=r[3];other<8;other+=2){
                    int e=(other>>1)&1,margin=3-(g&1)+e+2*r[3]-delta-2*j-x;
                    if(y>2*j+1-(g&1)||delta>f+1-(g&1)||margin<0||(r[3]!=0&&(margin==1||margin==2)))continue;
                    int z=HalfMask(dummy,total,other);
                    if(outer[g,other,z]==null)outer[g,other,z]=new List<ulong>();outer[g,other,z].Add(w);
                }
            }
        }
        var inner=new List<ulong>[4,8,8,64];piece=1;
        foreach(ulong tail in ins){
            ulong w=tail|(ulong)(uint)f;int pl=p-x;pref[p]=pl;for(int i=p;i<c;i++){pl+=B(w,i);pref[i+1]=pl;}
            int g=B(w,s)+2*B(w,s-1),key=f+2*B(w,c-2)+4*B(w,c-3);
            for(int other=r[3];other<8;other+=2){
                int z=HalfMask(w,total,other);if(inner[g,key,other,z]==null)inner[g,key,other,z]=new List<ulong>();inner[g,key,other,z].Add(tail);
            }
        }
        for(int g=0;g<4;g++)for(int key=0;key<8;key++)for(int other=r[3];other<8;other+=2)
            for(int xmask=0;xmask<64;xmask++)if(outer[g,other,xmask]!=null)
                for(int ymask=0;ymask<64;ymask++)if((xmask|ymask)==63&&inner[g,key,other,ymask]!=null){
                    if(answer[key,other]==null)answer[key,other]=new List<Prod>();
                    answer[key,other].Add(new Prod(outer[g,other,xmask],inner[g,key,other,ymask]));
                }
        return answer;
    }
    static long Size(List<Prod> rs){long tot=0;if(rs!=null)foreach(var u in rs)tot+=(long)u.x.Count*u.y.Count;return tot;}

    sealed class WildRules {
        public int[] row,op;int x,y,j,Y,h,k,outerWidth,tail;ushort[] flags;
        Dictionary<ulong,int[]> first=new Dictionary<ulong,int[]>();
        Dictionary<Tuple<int,int,int,ulong>,int[]> answer=new Dictionary<Tuple<int,int,int,ulong>,int[]>();
        public WildRules(BinaryReader f,int[] left,int[] right){
            row=left;op=right;j=left[0];x=left[1];y=left[2];h=right[0];Y=right[2];k=y-j-x;outerWidth=s-j;tail=s-h;
            int len=f.ReadInt32();if(len==0)return;flags=new ushort[len];for(int i=0;i<len;i++)flags[i]=f.ReadUInt16();
            if(len!=(x+1)*17*(Y+1)*16)throw new Exception("wild lookup width");
        }
        int[] First(ulong a){
            int[] rec;if(first.TryGetValue(a,out rec))return rec;
            int l=-1,r=-1;for(int i=0;i<outerWidth-1;i++)if(B(a,i)+B(a,i+1)==2){if(l<0)l=i;r=i+1;}
            if(l<0)throw new Exception("no repeated L");
            int one=0,b=0,big=0,hits=0;
            for(int i=0;i<outerWidth;i++){int gap=i+one-(s+k);
                if(i==l)b=i-one;if(i==r)big=i-one;if(i>l&&i<r&&gap>=0&&gap<=18)hits|=1<<gap;one+=B(a,i);}
            first[a]=rec=new[]{b,big,hits};return rec;
        }
        public int[] Query(ulong a,ulong oppositeTail){
            int[] f=First(a);var key=Tuple.Create(f[0],f[1],f[2],oppositeTail);int[] offer;
            if(answer.TryGetValue(key,out offer))return offer;offer=new int[y+1];for(int i=0;i<offer.Length;i++)offer[i]=255;
            int q=0,hr=0;for(int i=c-1;i>=tail&&q<=16;i--){
                if(B(oppositeTail,i)!=0){hr++;continue;}
                if(q>=1){
                    int pat=1;for(int ii=i-1;ii>=Math.Max(tail,i-3);ii--)pat=2*pat+B(oppositeTail,ii);
                    for(int side=0;side<2;side++){
                        int level=q+(side==0?1:-1),baseR=f[side];
                        if((f[2]&(1<<level))!=0||s<4*f[0]+2-k-level||s<2*j+4*(x-f[1])+x+k+level+3)continue;
                        int mask=flags[(((baseR*17+q)*(Y+1)+hr)*16)+pat];
                        for(int e=0;e<=y;e++)if((mask&(1<<e))!=0&&offer[e]>q+hr)offer[e]=q+hr;
                    }
                }
                q++;
            }
            answer.Add(key,offer);return offer;
        }
    }


    class Entry {
        public ulong a,b; public int index; public int[] need,gaps;
        public Entry(ulong x,ulong y,int[] u,int[] g){a=x;b=y;need=u;gaps=g;}
    }
    static List<Entry> ReadJoin(BinaryReader reader){
        int n=reader.ReadInt32();if(n<0)return null;var data=new List<Entry>(n);
        for(int i=0;i<n;i++){
            ulong a=reader.ReadUInt64(),b=reader.ReadUInt64();int n0=reader.ReadByte(),n1=reader.ReadByte();
            int[] x=new int[n0],y=new int[n1];for(int h=0;h<n0;h++)x[h]=reader.ReadByte();for(int h=0;h<n1;h++)y[h]=reader.ReadByte();
            var item=new Entry(a,b,x,y);item.index=i;data.Add(item);
        }return data;
    }
    static int[] noOffers=new int[0];static long wildCount;static bool projectionLimit;
    static int[] GapVector(ulong tail,int start){
        var gaps=new List<int>();int count=0;
        for(int j=c-1;j>=start;j--)if(B(tail,j)==0){count++;}else{gaps.Add(count);count=0;}
        gaps.Add(count);return gaps.ToArray();
    }
    static List<Entry> ProjectEntries(List<Entry> bank,List<ulong> ax,List<ulong> by,int tailStart,WildRules rules,
                    Dictionary<List<ulong>,HashSet<ulong>> sets,
                    Dictionary<Tuple<List<ulong>,List<ulong>>,List<Entry>> cache){
        var key=Tuple.Create(ax,by);List<Entry> out0;if(cache.TryGetValue(key,out out0))return out0;
        if(bank==null){
            if(wildCount+(long)ax.Count*by.Count>1250000){projectionLimit=true;return null;}
            out0=new List<Entry>();foreach(ulong v in by){var g=GapVector(v,tailStart);foreach(ulong u in ax)out0.Add(new Entry(u,v,rules.Query(u,v),g));}
            wildCount+=out0.Count;cache.Add(key,out0);return out0;
        }
        HashSet<ulong> x,y;if(!sets.TryGetValue(ax,out x))sets[ax]=x=new HashSet<ulong>(ax);
        if(!sets.TryGetValue(by,out y))sets[by]=y=new HashSet<ulong>(by);
        out0=new List<Entry>();foreach(var v in bank)if(x.Contains(v.a)&&y.Contains(v.b))out0.Add(v);
        cache.Add(key,out0);return out0;
    }
    static bool Offers(Entry a,Entry b){
        if(a.need.Length!=0&&a.need.Length!=b.gaps.Length)throw new Exception("incompatible donor vectors");
        for(int i=0;i<a.need.Length;i++)if(b.gaps[i]>=a.need[i])return true;
        return false;
    }
    static ulong GroupBits(int[] v){
        if(v.Length>10)throw new Exception("large group vector");
        ulong k=0;foreach(int n in v){if(n<0||(n>=63&&n!=255))throw new Exception("group digit");k=(k<<6)|(uint)(n==255?63:n);}
        return k;
    }
    static List<List<Entry>> GroupJoin(List<Entry> rows,Dictionary<List<Entry>,List<List<Entry>>> cache){
        List<List<Entry>> result;if(cache.TryGetValue(rows,out result))return result;
        var groups=new Dictionary<Tuple<ulong,ulong>,List<Entry>>();
        foreach(var row in rows){
            var key=Tuple.Create(GroupBits(row.need),GroupBits(row.gaps));List<Entry> group;
            if(!groups.TryGetValue(key,out group))groups[key]=group=new List<Entry>();group.Add(row);
        }
        result=new List<List<Entry>>(groups.Values);cache.Add(rows,result);return result;
    }
    static int ActualKey(ulong word){return B(word,0)+2*B(word,c-2)+4*B(word,c-3);}
    static bool Direct(ulong word,int[] l,int[] r,int other){
        int j=l[0],x=l[1],y=l[2],f=l[3],g=B(word,s),delta=y-j-x-(r[2]-r[0]-r[1]),total=c+delta;
        int margin=3-g+((other>>1)&1)+2*r[3]-delta-2*j-x;
        if(y>2*j+1-g||delta>f+1-g||margin<0||(r[3]!=0&&(margin==1||margin==2)))return false;
        piece=0;divide=c;pref[0]=0;for(int i=0;i<c;i++)pref[i+1]=pref[i]+B(word,i);
        return O(word,total,0)&&O(word,total,1)&&Bang(word,total,other,0)&&Bang(word,total,other,1)&&Neighbor(word,total,other,0)&&Neighbor(word,total,other,1);
    }
    static void Main(string[] args) {
        s=int.Parse(args[0]);c=2*s-1;if(c>63)throw new Exception("half width");
        var l=Array.ConvertAll(args[1].Split(','),int.Parse);var r=Array.ConvertAll(args[2].Split(','),int.Parse);
        long cap=long.Parse(args[3]),maxjoin=long.Parse(args[6]);pref=new int[c+1];Check.Setup(s,args[4]);Check.Load(args[5]);
        List<Entry> a,b;WildRules leftRules,rightRules;using(var f=new BinaryReader(File.OpenRead(args[7]))){a=ReadJoin(f);b=ReadJoin(f);leftRules=new WildRules(f,l,r);rightRules=new WildRules(f,r,l);}
        var u=Sparse(l,r);var v=args[1]==args[2]?u:Sparse(r,l);
        var leftCache=new Dictionary<Tuple<List<ulong>,List<ulong>>,List<Entry>>();
        var rightCache=new Dictionary<Tuple<List<ulong>,List<ulong>>,List<Entry>>();
        var sets=new Dictionary<List<ulong>,HashSet<ulong>>();
        var jobs=new List<Tuple<List<Entry>,List<Entry>>>();long joined=0,physical=0;
        for(int ix=0;ix<8;ix++)for(int iy=0;iy<8;iy++){
            var u0=u[ix,iy];var v0=v[iy,ix];if(u0==null||v0==null)continue;
            physical+=Size(u0)*Size(v0);
            foreach(var A in u0)foreach(var B in v0){
                List<Entry> first=null,second=null;
                if(b!=null){second=ProjectEntries(b,B.x,A.y,s-l[0],rightRules,sets,rightCache);if(second.Count==0)continue;}
                first=ProjectEntries(a,A.x,B.y,s-r[0],leftRules,sets,leftCache);if(projectionLimit){Console.WriteLine("projection limit");return;}
                if(first.Count==0)continue;
                if(second==null){second=ProjectEntries(b,B.x,A.y,s-l[0],rightRules,sets,rightCache);if(projectionLimit){Console.WriteLine("projection limit");return;}}
                if(second.Count==0)continue;
                joined+=(long)first.Count*second.Count;jobs.Add(Tuple.Create(first,second));
            }
        }
        Console.WriteLine("signed={0} physical={1} joined={2} rectangles={3}",(a==null||b==null?-1L:(long)a.Count*b.Count),physical,joined,jobs.Count);
        if(args.Length>8 && args[8]=="control"){
            foreach(var set in new[]{Tuple.Create(a,leftRules),Tuple.Create(b,rightRules)})foreach(var row in set.Item1){var check=set.Item2.Query(row.a,row.b);if(check.Length!=row.need.Length)throw new Exception("offer length");for(int h=0;h<check.Length;h++)if(check[h]!=row.need[h])throw new Exception("offer value");}
            Console.WriteLine("validated-donor-vectors={0}",a.Count+b.Count);
            var seen=new HashSet<ulong>();foreach(var job in jobs)foreach(var A in job.Item1)foreach(var B in job.Item2){
                ulong id=((ulong)(uint)A.index<<32)|(uint)B.index;
                if(!seen.Add(id))throw new Exception("duplicate compatible word");
            }
            long yes=0,no=0;
            foreach(var A in a)foreach(var B in b){
                ulong U=A.a|B.b,V=B.a|A.b,id=((ulong)(uint)A.index<<32)|(uint)B.index;
                bool direct=Direct(U,l,r,ActualKey(V))&&Direct(V,r,l,ActualKey(U));
                if(direct!=seen.Contains(id))throw new Exception("complete-half criterion disagrees "+A.index+" "+B.index);
                if(direct)yes++;else no++;
            }
            Console.WriteLine("direct-compatible={0} direct-excluded={1}",yes,no);return;
        }
        var groupCache=new Dictionary<List<Entry>,List<List<Entry>>>();
        long raw=0,match=0,unknown=0,signed=0,late=0,turned=0,groupPairs=0;
        foreach(var job in jobs){
            var left=GroupJoin(job.Item1,groupCache);var right=GroupJoin(job.Item2,groupCache);
            groupPairs+=(long)left.Count*right.Count;
            if(groupPairs>maxjoin){Console.WriteLine("group limit {0}",groupPairs);return;}
            foreach(var first in left)foreach(var second in right){
                long count=(long)first.Count*second.Count;raw+=count;
                if(Offers(first[0],second[0])||Offers(second[0],first[0])){signed+=count;continue;}
                long available=Math.Min(count,Math.Max(0,cap-match));match+=count;
                if(available==0)continue;
                foreach(var A in first){
                    foreach(var B in second){
                        int value=Check.Full(A.a|B.b,B.a|A.b,c);
                        if(value==0){unknown++;if(unknown<=2)Console.WriteLine("unmatched "+(A.a|B.b)+" "+(B.a|A.b));}
                        if(value==2)late++;if(value==3)turned++;
                        if(--available==0)break;
                    }
                    if(available==0)break;
                }
            }
        }
        Console.WriteLine("group-pairs={0}",groupPairs);
        if(raw!=joined)throw new Exception("join count");
        Console.WriteLine("labeled={0} donors={1} turned={2} signedDonors={3} untested={4} misses={5}",match-Math.Max(0,match-cap)-unknown,late,turned,signed,Math.Max(0,match-cap),unknown);
    }
}

