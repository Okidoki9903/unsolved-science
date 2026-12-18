using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

public static class FourRegions {
    static Dictionary<string,List<int[]>> boxmap=new Dictionary<string,List<int[]>>();
    class ProfileGroup {
        public string name; public int[] ids; public int nr,e; public int[][] direct; public int[][] bases;
        public int[] cutoff; public int[][][] absorb;
    }
    static int[] ReadInts(StreamReader s) { return Array.ConvertAll(s.ReadLine().Split(' '),int.Parse); }
    static int Mod(int n,int d){ return ((n%d)+d)%d; }
    static int Floor(int a,int d) { return (a-Mod(a,d))/d; }
    static int Ceil(int a,int d) { return -Floor(-a,d); }
    static int Max(int a,int b){return Math.Max(a,b);}
    static int Min(int a,int b){return Math.Min(a,b);}
    // Retain exactly x such that a*x+b >= 0.
    static void AtLeast(int a,int b,ref int lo,ref int hi){
        if(a>0)lo=Max(lo,Ceil(-b,a)); else if(a<0)hi=Min(hi,Floor(b,-a)); else if(b<0)hi=lo-1;
    }
    static int[] slopes={-4,4,0,0};
    static void Satisfy(int ss,int sc,int[] off,int o,int i,int k,int n,int e,
                        int geom,ref int lo,ref int hi) {
        AtLeast(-ss,geom-sc,ref lo,ref hi);
        AtLeast(slopes[k]-ss,off[k]-sc,ref lo,ref hi);
        AtLeast(3*(slopes[o]+slopes[i])-ss,3*(off[o]+off[i]+e)-n+1-sc,ref lo,ref hi);
    }
    static List<ProfileGroup> Read(string file) {
        var groups=new List<ProfileGroup>();
        using(var s=new StreamReader(file))while(!s.EndOfStream){
            var h=s.ReadLine().Split(' ');var g=new ProfileGroup();
            g.name=h[1];g.ids=new[]{int.Parse(h[2]),int.Parse(h[3]),int.Parse(h[4])};
            g.nr=int.Parse(h[5]);g.e=int.Parse(h[6]);g.direct=new int[int.Parse(h[7])][];
            int count=int.Parse(h[8]);g.cutoff=new int[count];g.absorb=new int[count][][];
            for(int i=0;i<g.direct.Length;i++)g.direct[i]=ReadInts(s);
            g.bases=new int[int.Parse(h[9])][];for(int hrow=0;hrow<g.bases.Length;hrow++)g.bases[hrow]=ReadInts(s);
            for(int z=0;z<count;z++){
                var p=ReadInts(s);int d=p[0];g.cutoff[d]=p[1];g.absorb[d]=new int[p[2]][];
                for(int i=0;i<p[2];i++)g.absorb[d][i]=ReadInts(s);
            }
            groups.Add(g);
        }
        return groups;
    }
    // Fix the least two loads c,d. On b=4x+j every remaining front inequality is affine in x.
    static int[] Uncovered(ProfileGroup g,int n,int d){
        int sr=4*Mod(2*(n-1),3),e=g.e,absCap=-1;
        var seconds=new List<int[]>();
        foreach(var p in g.absorb[d]){
            int R=p[0],umin=p[1],spread=p[2],cost=p[3],E=e+d+cost;
            int top=Floor(n-1,3)-R;
            while(Mod(top,4)!=0 && Mod(top,4)!=(R%2==0?1:3))top--;
            if(top>=2*R+1)seconds.Add(new[]{top,cost});
            if(n<3*R-2*E)continue;
            int s=Min(Floor(n-13,8),Floor(n-9*R-4,5));
            s-=Mod(s-sr,12);
            if(s<Max(2*R+1,2*(2*R+1-umin)+6))continue;
            int cap=Floor(n+s-1,3)-R-spread;
            if(cap>=4)absCap=Max(absCap,cap);
        }
        int highCap=-1,lowCap=-1;
        foreach(var t in g.bases){
            int R=t[0],U=t[1],V=t[2],w=t[3],L=t[4],p=Floor(n-13,9)-R;
            while(Mod(p,4)!=0 && Mod(p,4)!=(R%2==0?1:3))p--;
            if(p<2*R+1)continue;
            if(w<0){
                int D=Max(0,Max(-w,V)-U),G=Max(0,L-Min(-w,V)+1);
                highCap=Max(highCap,p-D-G-2*d-1);
            }else if(p>=d+w){
                int D=Max(0,V-U);
                lowCap=Max(lowCap,p-7*d-D);
            }
        }
        var intervals=new List<Tuple<int,int>>();
        for(int c=Max(Max(absCap,highCap)+1,d);3*c<=n-e-d;c++){
            int end=Floor(n-e-d-c,2);
            int secondary=c-1;
            foreach(var p in seconds) secondary=Max(secondary,p[1]+Max(p[0]-2*c-1,Floor(p[0]-c-1,2)));
            if(c<=lowCap && secondary>=2*d-1)continue;
            if(c<=lowCap) end=Min(end,2*d-1);
            if(secondary>=end)continue;
            for(int residue=0;residue<4;residue++){
                int start=Ceil(Max(c,secondary+1)-residue,4),last=Floor(end-residue,4);
                if(start>last)continue;
                int[] off={n-e-d-c-residue,residue,c,d};
                intervals.Clear();bool all=false;
                foreach(var q in g.direct){
                    int o=q[0],i=q[1],k=q[2],R=q[3],delta=q[4],s=q[5],lo=start,hi=last;
                    if((q[6]%2!=q[7]%2)||(q[6]%2!=q[8]%2))continue;
                    if(s>=0 && 2*s<=delta)continue;
                    int geom=Min(Floor(n-9*R-4,5),Floor(n-6*delta-1,2));
                    AtLeast(slopes[o],off[o]-R+e,ref lo,ref hi);
                    if(lo>hi)continue;
                    int baseReq=6*delta-n+1+3*(e+off[o]);
                    if(s<0){
                        int s0=2*R+1+Mod(sr-(2*R+1),12);
                        Satisfy(0,s0,off,o,i,k,n,e,geom,ref lo,ref hi);
                        if(lo>hi)continue;
                        Satisfy(3*slopes[o],baseReq+Mod(sr-baseReq,12),off,o,i,k,n,e,geom,ref lo,ref hi);
                    }else{
                        AtLeast(-3*slopes[o],s-baseReq,ref lo,ref hi);
                        if(lo>hi)continue;
                        Satisfy(0,s,off,o,i,k,n,e,geom,ref lo,ref hi);
                    }
                    if(lo<=hi){
                        if(lo==start && hi==last){all=true;break;}
                        intervals.Add(Tuple.Create(lo,hi));
                    }
                }
                if(all)continue;
                intervals.Sort();int x=start;
                foreach(var t in intervals){
                    for(int v=x;v<t.Item1;v++){int bb=4*v+residue;int[] l={n-e-d-c-bb,bb,c,d};if(!ActualRepair(g,n,l)){return l;}}
                    x=Max(x,t.Item2+1);
                }
                for(int v=x;v<=last;v++){int bb=4*v+residue;int[] l={n-e-d-c-bb,bb,c,d};if(!ActualRepair(g,n,l)){return l;}}
            }
        }
        return null;
    }


    static Dictionary<int,List<int[]>> holemap=new Dictionary<int,List<int[]>>();
    static Dictionary<int,int[]> specialHoles=new Dictionary<int,int[]>();
    static Dictionary<string,bool[]> compmap=new Dictionary<string,bool[]>();
    class Multi {
        public int o,i,j,k,R,K,D,def,shift;public bool[] sums;
    }
    static Dictionary<string,List<Multi>> multi=new Dictionary<string,List<Multi>>();
    static int Find(int[] a,int i){while(i!=a[i]){a[i]=a[a[i]];i=a[i];}return i;}
    // Connected owners must move together; subset sums give all certified moved counts.
    static bool[] ComponentSums(int n,int R,int u,int s,int[] hole,int special=0) {
        string id=n+","+R+","+u+","+s+","+special;
        bool[] output;if(compmap.TryGetValue(id,out output))return output;
        int r=(n-1-2*s)/3,F=2*r+1,B=F+s;int[] own=new int[2*B+1],par=new int[B],size=new int[B];
        for(int x=1;x<=F;x++){int y=x<=r?n+1-x:5*r+3+2*s-x;own[x]=own[y]=x-1;}
        for(int ix=0;ix<s;ix++){own[F+hole[2*ix]]=own[F+hole[2*ix+1]]=F+ix;}
        for(int h=0;h<B;h++)par[h]=h;
        int comb=n-2*R+u;
        for(int q=1;2*q<comb;q++)par[Find(par,own[q])]=Find(par,own[comb-q]);
        for(int h=0;h<B;h++)size[Find(par,h)]++;
        output=new bool[B+1];output[0]=true;
        foreach(int z in size)if(z>0)for(int h=B;h>=z;h--)output[h]|=output[h-z];
        compmap[id]=output;return output;
    }
    static List<Multi> Multis(ProfileGroup g,int n) {
        string key=g.name+String.Join(",",g.ids)+","+n;
        List<Multi> ans;if(multi.TryGetValue(key,out ans))return ans;
        ans=new List<Multi>();
        foreach(var row in g.direct){
            int o=row[0],one=row[1],three=row[2],two=6-o-one-three,R=row[3],typ=row[5];
            int[] marks={one,two,three},us={row[6],row[7],row[8]};
            var slots=new List<int[]>();
            if(row.Length>9)slots.Add(specialHoles[row[9]]);
            else if(typ<0){
                if(holemap.ContainsKey(R))slots.AddRange(holemap[R]);
            }else if(typ==0){slots.Add(new int[]{});}
            else if(typ==1){slots.Add(new[]{1,2});}
            else if(typ==2){slots.Add(new[]{1,4,2,3});}
            foreach(var hole in slots){
                int s=hole.Length/2;
                if(Mod(n-1-2*s,3)!=0)continue;
                int r=(n-1-2*s)/3,K=r+s-R,def=R+s+1;
                if(K<2*def-1 || (K%4!=0 && K%4!=(def%2==1?1:3)))continue;
                for(int h=0;h<3;h++){
                    int j=(h+1)%3,k=(h+2)%3;
                    var m=new Multi();m.o=o;m.i=marks[h];m.j=marks[j];m.k=marks[k];m.R=R;m.K=K;
                    m.D=Max(0,Max(us[j],us[k])-us[h]);m.def=def;m.shift=us[k]-us[j];m.sums=ComponentSums(n,R,us[h],s,hole,row.Length>9?row[9]:0);
                    ans.Add(m);
                }
            }
        }
        multi[key]=ans;return ans;
    }

    static Dictionary<int,int[]> suffpairs=new Dictionary<int,int[]>();
    static Dictionary<string,int[]> leftCap=new Dictionary<string,int[]>();
    // Mark forbidden suffix owners literally and retain a lower bound on the room left.
    static int[] Capacities(Multi m){
        string key=m.K+","+m.def+","+m.D+","+m.shift;
        int[] cap;if(leftCap.TryGetValue(key,out cap))return cap;
        int n=m.K;cap=new int[n+1];for(int i=0;i<=n;i++)cap[i]=-1;
        int[] xy;if(!suffpairs.TryGetValue(n*1000+m.def,out xy)){leftCap[key]=cap;return cap;}
        int[] own=new int[2*n+1];bool[] locked=new bool[n];var bad=new int[n][];
        for(int p=0;p<2*n;p++)own[xy[p]]=p/2;
        for(int q=1;q<=m.D;q++)locked[own[q]]=true;
        for(int i=0;i<n;i++){
            var bs=new HashSet<int>();bs.Add(i);
            for(int a=2*i;a<=2*i+1;a++){int q=xy[a]+m.shift;if(q>0 && q<=2*n)bs.Add(own[q]);}
            bad[i]=bs.ToArray();
        }
        int avail=locked.Count(t=>!t);var rng=new Random(37931);
        cap[0]=avail;
        for(int rep=0;rep<12;rep++){
            int[] order=Enumerable.Range(0,n).OrderBy(q=>rng.Next()).ToArray();
            bool[] selected=new bool[n];bool[] blocked=(bool[])locked.Clone();int room=avail;
            for(int cnt=1;cnt<=avail;cnt++){
                int best=-1,price=4;
                foreach(int i in order){
                    if(selected[i] || locked[i])continue;int add=0;
                    foreach(int j in bad[i])if(!blocked[j])add++;
                    if(add<price){best=i;price=add;if(price==0)break;}
                }
                if(best<0)throw new Exception("suffix count");
                selected[best]=true;foreach(int j in bad[best])blocked[j]=true;room-=price;
                if(room>cap[cnt])cap[cnt]=room;
            }
        }
        leftCap[key]=cap;return cap;
    }

    // One high mark on the front, two on the suffix; allow a few extra front-color rows there.
    static bool MultipleSuffix(ProfileGroup g,int n,int[] loads){
        foreach(var c in Multis(g,n)){
            if(loads[c.o]<c.R-g.e)continue;
            int x=loads[c.j],y=loads[c.k],min=Min(x,y);
            int need=x+y+min+(min>0?1:0),slack=c.K-c.D-need;
            if(slack<0){
                if(loads[c.i]<c.sums.Length && c.sums[loads[c.i]] && x+y<=c.K-c.D && x<=c.K){
                    int[] cc=Capacities(c);if(cc[x]>=y)return true;
                }
                continue;
            }
            for(int t=0;t<=Min(slack/5,loads[c.i]);t++){
                int count=loads[c.i]-t;
                if(count<c.sums.Length && c.sums[count])return true;
            }
        }
        return false;
    }


    static Dictionary<string,List<int[]>> fixedmap=new Dictionary<string,List<int[]>>();
    static List<int[]> EmptyHole=new List<int[]>{new int[]{}};
    // The fourth fan has been paid in the seed; try either remaining high mark on the front.
    static bool FixedAllocation(ProfileGroup gr,int n,int[] sorted){
        int[] a=new int[4];for(int z=0;z<3;z++)a[gr.ids[z]]=sorted[z];a[6-gr.ids.Sum()]=sorted[3];
        for(int w=0;w<4;w++){
            int d=a[w];if(d>52)continue;
            string key=gr.name+","+(n%4/2)+","+w+","+d;
            List<int[]> candidates;if(!fixedmap.TryGetValue(key,out candidates))continue;
            foreach(var p in candidates){
                int o=p[0],b=p[1],c=p[2],R=p[3],U=p[4],V=p[5],g=p[6],E=gr.e+d+g;
                if(a[o]<R-E || a[b]<g || n<9*R+4)continue;
                int B=a[b]-g,C=a[c];
                List<int[]> holes;holemap.TryGetValue(R,out holes);
                for(int h= -1;h<(holes==null?0:holes.Count);h++){
                    int[] hole=h<0?EmptyHole[0]:holes[h];int s=hole.Length/2;
                    if(Mod(n-1-2*s,3)!=0)continue;
                    int r=(n-1-2*s)/3,K=r+s-R,D=R+s+1;
                    if(K<2*D-1 || (K%4!=0 && K%4!=(D%2==1?1:3)))continue;
                    for(int turn=0;turn<2;turn++){
                        int v=turn==0?U:V,u=turn==0?V:U;
                        int bf=turn==0?B:C,cs=turn==0?C:B;
                        if(cs>K)continue;
                        var sums=ComponentSums(n,R,v,s,hole);int top=sums.Length-1;
                        for(int t=Max(0,bf-top);t<=Min(bf,K-cs);t++){
                            if(!sums[bf-t])continue;
                            int guard=bf==t?0:Max(0,u-v);
                            if(K-guard<t+cs)continue;
                            if(t+cs+Min(cs,t)+(Min(cs,t)>0?1:0)<=K-guard)return true;
                            var cut=new Multi();cut.K=K;cut.D=guard;cut.def=D;cut.shift=u-v;
                            if(Capacities(cut)[t]>=cs)return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    static Dictionary<string,List<int[]>> hallmap=new Dictionary<string,List<int[]>>();
    static ProfileGroup lastHull;static int hn,hc,hd;static List<Tuple<int,int>> hIntervals=new List<Tuple<int,int>>();
    // Each of the fourteen Hall inequalities is an interval condition on the one variable b.
    static bool Hall(ProfileGroup g,int n,int[] sorted){
        List<int[]> hs;if(!hallmap.TryGetValue(g.name+","+n,out hs))return false;
        int c=sorted[2],d=sorted[3],b=sorted[1];
        if(lastHull!=g||hn!=n||hc!=c||hd!=d){
            lastHull=g;hn=n;hc=c;hd=d;hIntervals.Clear();
            int[] slope=new int[4],off=new int[4],der=new int[15],baseSum=new int[15];
            off[g.ids[0]]=n-g.e-c-d;off[g.ids[2]]=c;off[6-g.ids.Sum()]=d;slope[g.ids[0]]=-1;slope[g.ids[1]]=1;
            for(int S=1;S<15;S++)for(int h=0;h<4;h++)if((S&(1<<h))!=0){der[S]+=slope[h];baseSum[S]+=off[h];}
            foreach(var row in hs){
                int lo=c,hi=(n-g.e-c-d)/2;
                for(int h=0;h<4 && lo<=hi;h++)AtLeast(slope[h],off[h]-row[h],ref lo,ref hi);
                for(int S=1;S<15 && lo<=hi;S++){
                    int bound=row[3+S]-baseSum[S];for(int h=0;h<4;h++)if((S&(1<<h))!=0)bound+=row[h];
                    AtLeast(-der[S],bound,ref lo,ref hi);
                }
                if(lo<=hi)hIntervals.Add(Tuple.Create(lo,hi));
            }
        }
        foreach(var iv in hIntervals)if(iv.Item1<=b&&b<=iv.Item2)return true;return false;
    }

    static int[][] Permutations(int k){
        var ans=new List<int[]>();Action<List<int>> go=null;
        go=xs=>{if(xs.Count==k){ans.Add(xs.ToArray());return;}
            for(int v=0;v<k;v++)if(!xs.Contains(v)){xs.Add(v);go(xs);xs.RemoveAt(xs.Count-1);}
        };go(new List<int>());return ans.ToArray();
    }
    static int[][] seq3=Permutations(3),seq4=Permutations(4);
    // Fix all end labels. A simple row has two allowable starting labels, or a singleton.
    static bool FrontAnchorMatching(int n,int R,int s,int[] us,int[] quotas){
        if((n-1-2*s)%3!=0 || quotas.Any(q=>q<0))return false;
        int r=(n-1-2*s)/3,D=R+s+1,K=r+s-R,F=2*r+1,span=3*n+2,T=3*n-2*R;
        if(K<2*D-1 || (K%4!=0 && K%4!=(D%2==1?1:3)))return false;
        int[] hub=us.Select(u=>u==0?0:T+u).ToArray(),sign=us.Select(u=>u==0?1:-1).ToArray();
        int k=us.Length,M=2*(F+s);int[][] orders=k==3?seq3:seq4;
        int[] pa=new int[span],vcount=new int[span],ecount=new int[span],xs=new int[F],ys=new int[F],vs=new int[F],edges=new int[F];
        bool[] used=new bool[span];
        for(int tail=0;tail<k;tail++){
            if(quotas[tail]<K)continue;
            for(int hole=0;hole<(s==0?1:k);hole++){
                int[] rem=(int[])quotas.Clone();rem[tail]-=K;rem[hole]-=s;if(rem[hole]<0)continue;
                foreach(int[] order in orders)for(int mode=0;mode<2;mode++){
                    int at=0;
                    for(int z=0;z<k;z++) for(int l=0;l<rem[order[z]];l++)vs[at++]=order[z];
                    if(at!=F)throw new Exception("mixed row quotas");
                    Array.Clear(used,0,span);
                    int ta=hub[tail]+sign[tail]*(n+M+1),tb=hub[tail]+sign[tail]*(n+2*(n-R));
                    for(int v=Min(ta,tb);v<=Max(ta,tb);v++)used[v]=true;
                    bool bad=false;
                    for(int q=F+1;q<=F+2*s;q++){
                        int v=hub[hole]+sign[hole]*(n+q);if(used[v]){bad=true;break;}used[v]=true;
                    }
                    if(bad)continue;
                    for(int h=0;h<F;h++){
                        int x=mode==0?(h<=r?r+1+h:h-r):h+1;
                        int y=x<=r?n+1-x:5*r+3+2*s-x;
                        xs[h]=x;ys[h]=y;
                        int i=vs[h],v=hub[i]+sign[i]*(n+y);
                        if(used[v]){bad=true;break;}used[v]=true;
                    }
                    if(bad)continue;
                    for(int h=0;h<span;h++)pa[h]=-1;
                    for(int h=0;h<F;h++){
                        int i=vs[h],x=xs[h],y=ys[h],a=hub[i]+sign[i]*(n+x),b=hub[i]+sign[i]*(y-x);
                        if(used[a] && used[b]){bad=true;break;}
                        if(!used[a] && pa[a]<0)pa[a]=a;
                        if(!used[b] && pa[b]<0)pa[b]=b;
                        edges[h]=used[a]?b:a;
                        if(!used[a]&&!used[b])pa[Find(pa,a)]=Find(pa,b);
                    }
                    if(bad)continue;
                    Array.Clear(vcount,0,span);Array.Clear(ecount,0,span);
                    for(int h=0;h<span;h++)if(pa[h]>=0)vcount[Find(pa,h)]++;
                    for(int h=0;h<F;h++){int u=Find(pa,edges[h]);ecount[u]++;if(ecount[u]>vcount[u]){bad=true;break;}}
                    if(!bad)return true;
                }
            }
        }
        return false;
    }
    static bool MixedFront(ProfileGroup gr,int n,int[] sorted){
        int[] a=new int[4];for(int z=0;z<3;z++)a[gr.ids[z]]=sorted[z];a[6-gr.ids.Sum()]=sorted[3];
        foreach(var p in gr.direct){
            int o=p[0],i=p[1],k=p[2],j=6-o-i-k,R=p[3],stype=p[5];
            if(n<9*R+4 || sorted[o]<R-gr.e)continue;
            int[] q={sorted[o]-R+gr.e,sorted[i],sorted[j],sorted[k]},u={0,p[6],p[7],p[8]};
            if(stype>=0){if(FrontAnchorMatching(n,R,stype,u,q))return true;continue;}
            for(int s=2*R+1;5*s+9*R+4<=n;s++)if((s%4==0 || s%4==(R%2==0?1:3)) && FrontAnchorMatching(n,R,s,u,q))return true;
        }
        for(int w=0;w<4;w++){
            int d=a[w];if(d>52)continue;
            List<int[]> records;if(!fixedmap.TryGetValue(gr.name+","+(n%4/2)+","+w+","+d,out records))continue;
            foreach(var p in records){
                int o=p[0],b=p[1],c=p[2],R=p[3],U=p[4],V=p[5],g=p[6],E=gr.e+d+g;
                if(n<9*R+4 || a[o]<R-E || a[b]<g)continue;
                int[] q={a[o]-R+E,a[b]-g,a[c]},u={0,U,V};
                if(FrontAnchorMatching(n,R,0,u,q))return true;
                for(int s=2*R+1;5*s+9*R+4<=n;s++)if((s%4==0 || s%4==(R%2==0?1:3)) && FrontAnchorMatching(n,R,s,u,q))return true;
            }
        }
        return false;
    }

    // Remaining tests use suffix room, explicit label options, and component counts.
    static bool ActualRepair(ProfileGroup g,int n,int[] loads){
        if(loads[2]==0)return true; // The all-order two-loaded-hub theorem.
        List<int[]> bx;
        if(boxmap.TryGetValue(g.name,out bx)){
            int[] named=new int[4];for(int z=0;z<3;z++)named[g.ids[z]]=loads[z];named[6-g.ids.Sum()]=loads[3];
            foreach(var row in bx)if(n>=row[4] && named[row[1]]<=row[5] && named[row[2]]<=row[6] && named[row[3]]<=row[7])return true;
        }
        if(Hall(g,n,loads) || MultipleSuffix(g,n,loads) || FixedAllocation(g,n,loads))return true;
        foreach(var t in g.direct){
            int o=t[0],i=t[1],k=t[2],R=t[3],delta=t[4],s=t[5];
            if(loads[o]<R-g.e)continue;
            int lastS=s<0?Min(loads[k],Floor(n-9*R-4,5)):s;
            bool variable=s<0;int sr=Mod(2*(n-1),3),firstS=variable?2*R+1+Mod(sr-2*R-1,3):s;
            for(s=firstS;s<=lastS;s+=3){
            if(loads[k]<s)continue;
            int j=6-o-i-k,r=(n-1-2*s)/3,K=r+s-R,B=2*r+1+s,F=2*r+1,m=n-R;
            if(r<3*R+s+1)continue;
            if(variable && (Mod(s,4)!=0 && Mod(s,4)!=(R%2==0?1:3) || Mod(K,4)!=0 && Mod(K,4)!=((R+s)%2==0?1:3)))continue;
            int f=K-loads[o]+R-g.e;
            if(f<0 || f>loads[i] || f>K)continue;
            int a=loads[i]-f,b=loads[j];
            if(a+b+loads[k]-s!=F)throw new Exception("simple quotas");
            int U=t[6],V=t[7],W=t[8];
            var occupied=new HashSet<int>();
            for(int z=F+1;z<=F+2*s;z++)occupied.Add(W-z);
            var xs=new int[F];var ys=new int[F];var offsets=new int[F];
            for(int h=0;h<F;h++){
                int x=(h<=r?r+1+h:h-r),y=(x<=r?n+1-x:5*r+3+2*s-x),v=(h<a?U:h<a+b?V:W);
                xs[h]=x;ys[h]=y;offsets[h]=v;
                if(!occupied.Add(v-y))throw new Exception("end collision");
            }
            var names=new Dictionary<int,int>();int[] parent=new int[2*F],verts=new int[2*F],edges=new int[2*F],price=new int[2*F],first=new int[F];
            bool bad=false;
            for(int h=0;h<F;h++){
                int x=xs[h],jgap=ys[h]-x,v=offsets[h];
                int normal=v-x,pivot=n+v-jgap;
                int[] options={normal,pivot};int a1=-1,a2=-1;
                foreach(int option in options){
                    if(occupied.Contains(option))continue;
                    int id;
                    if(!names.TryGetValue(option,out id)){id=names.Count;names[option]=id;parent[id]=id;}
                    if(a1<0)a1=id;else a2=id;
                }
                if(a1<0){bad=true;break;}
                first[h]=a1;
                if(a2>=0)parent[Find(parent,a1)]=Find(parent,a2);
            }
            if(bad)continue;
            foreach(var kv in names){
                int id=Find(parent,kv.Value);verts[id]++;
                int q=2*m+kv.Key-n;if(q>2*B && q<=2*m)price[id]++;
            }
            for(int h=0;h<F;h++)edges[Find(parent,first[h])]++;
            int required=0;
            for(int id=0;id<names.Count;id++)if(verts[id]>0){
                if(edges[id]>verts[id]){bad=true;break;}
                required+=price[id]-(edges[id]<verts[id] && price[id]>0?1:0);
            }
            if(!bad && required<=f)return true;
            }
        }
        return MixedFront(g,n,loads);
    }

    static void Scan(string file,int bottom,int top){
        boxmap.Clear();holemap.Clear();compmap.Clear();multi.Clear();leftCap.Clear();suffpairs.Clear();
        hallmap.Clear();
        string hallf=Path.Combine(Path.GetDirectoryName(file),"physical-hall.txt");
        if(File.Exists(hallf))foreach(string l in File.ReadLines(hallf)){
            if(String.IsNullOrWhiteSpace(l))continue;var fs=l.Split(' ');string id=fs[0]+","+fs[1];
            if(!hallmap.ContainsKey(id))hallmap[id]=new List<int[]>();
            hallmap[id].Add(Array.ConvertAll(fs.Skip(2).ToArray(),int.Parse));
        }
        specialHoles.Clear();string sf=Path.Combine(Path.GetDirectoryName(file),"special-holes.txt");
        if(File.Exists(sf))foreach(string l in File.ReadLines(sf)){
            if(String.IsNullOrWhiteSpace(l))continue;var zz=Array.ConvertAll(l.Split(' '),int.Parse);specialHoles[zz[0]]=zz.Skip(1).ToArray();
        }
        fixedmap.Clear();
        string fi=Path.Combine(Path.GetDirectoryName(file),"fixed-permute.txt");
        if(File.Exists(fi))foreach(string line in File.ReadLines(fi)){
            if(String.IsNullOrWhiteSpace(line))continue;var f=line.Split(' ');var t=Array.ConvertAll(f.Skip(1).ToArray(),int.Parse);
            string key=f[0]+","+t[0]+","+t[4]+","+t[5];
            if(!fixedmap.ContainsKey(key))fixedmap[key]=new List<int[]>();
            fixedmap[key].Add(new[]{t[1],t[2],t[3],t[6],t[7],t[8],t[9]});
        }
        string suff=Path.Combine(Path.GetDirectoryName(file),"actual-suffixes.txt");
        if(File.Exists(suff))foreach(string line in File.ReadLines(suff)){
            if(String.IsNullOrWhiteSpace(line))continue;var all=Array.ConvertAll(line.Split(' '),int.Parse);
            suffpairs[1000*all[0]+all[1]]=all.Skip(2).ToArray();
        }
        string holefile=Path.Combine(Path.GetDirectoryName(file),"hole-slots.txt");
        if(File.Exists(holefile))foreach(var row in File.ReadLines(holefile)){
            if(String.IsNullOrWhiteSpace(row))continue;
            var t=Array.ConvertAll(row.Split(' '),int.Parse);
            if(!holemap.ContainsKey(t[0]))holemap[t[0]]=new List<int[]>();
            holemap[t[0]].Add(t.Skip(2).ToArray());
        }
        string boxes=Path.Combine(Path.GetDirectoryName(file),"boxes.txt");
        if(File.Exists(boxes))foreach(var line in File.ReadLines(boxes)){
            if(String.IsNullOrWhiteSpace(line))continue;
            var fields=line.Split(' ');string name=fields[0];var vals=Array.ConvertAll(fields.Skip(1).ToArray(),int.Parse);
            if(!boxmap.ContainsKey(name))boxmap[name]=new List<int[]>();
            boxmap[name].Add(vals);
        }
        var groups=Read(file);int tests=0;
        for(int n=top;n>=bottom;n--){
            multi.Clear();compmap.Clear();
            foreach(var g in groups){
                if(g.nr!=n%12)continue;
                for(int d=0;d<g.cutoff.Length && 4*d<=n-g.e;d++){
                    if(n>=g.cutoff[d])continue;
                    tests++;var bad=Uncovered(g,n,d);
                    if(bad!=null){
                        throw new Exception(String.Format("Uncovered order {0}, core {1}, hubs {2}, loads {3}",n,g.name,String.Join(",",g.ids),String.Join(",",bad)));
                    }
                }
            }
        }
        Console.WriteLine("covered {0}..{1}; checked groups {2}",bottom,top,tests);
    }

    public static int Main(string[] args) {
        if(args.Length!=1)throw new ArgumentException("Expected generated integer input directory");
        Scan(Path.Combine(args[0],"regions.dat"),5,937);
        return 0;
    }
}
