// Permutation-voltage degree-D covers of the 5x12 + 5x12 protograph support of the repo [[132,24,7]].
// X check (i,s) contains qubit (q, sig_{iq}(s)); Z check (j,t) contains qubit (q, tau_{jq}(t)).
// Commutation: for all (i,j,s): multiset { tau_{jq}^{-1} sig_{iq}(s) : q common } has even multiplicities.
// Gauge: spanning-tree edges = identity. DFS with forced-edge propagation; leaves screened exactly
// (meet in the middle) for logicals of weight <= 6 in both sectors.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u128; typedef uint32_t u32; typedef uint64_t u64;
int D; int NG; vector<array<uint8_t,6>> G; vector<vector<uint16_t>> MUL; vector<uint16_t> INV; unordered_map<u32,int> P2I;
u32 code(const array<uint8_t,6>&p){u32 c=0;for(int i=0;i<D;i++)c=c*6+p[i];return c;}
int supp[2][5][6]; // qubit orbit lists
// edges: id = sec*30 + chk*6 + pos
int eq_[60]; int ev[60]; bool asg[60]; bool tree[60];
struct Con{int m; int xe[4], ze[4]; int i,j;}; vector<Con> cons; vector<int> econs[60];
mt19937_64 rng;
struct Tw{int m; int ea[3], eb[3];}; vector<Tw> tws; vector<int> etw[60]; bool useTwin=false; int minCyc=1;
bool twin2only=false;
bool twok(const Tw&t){ if(twin2only&&t.m!=2) return true; for(int k=0;k<t.m;k++) if(!asg[t.ea[k]]||!asg[t.eb[k]]) return true;
  for(int s=0;s<D;s++){ int w0=G[ev[t.eb[0]]][G[INV[ev[t.ea[0]]]][s]]; bool all=true;
    for(int k=1;k<t.m;k++) if(G[ev[t.eb[k]]][G[INV[ev[t.ea[k]]]][s]]!=w0){all=false;break;}
    if(all) return false; }
  if(minCyc>1&&t.m==2){ // heuristic: ratio w1^{-1}w2 must have all cycles >= minCyc (cycle of length l gives a kernel vector of weight 2l)
    int w1=MUL[ev[t.eb[0]]][INV[ev[t.ea[0]]]], w2=MUL[ev[t.eb[1]]][INV[ev[t.ea[1]]]]; int r=MUL[INV[w1]][w2];
    for(int s=0;s<D;s++){int l=0,x=s; do{x=G[r][x];l++;}while(x!=s); if(l<minCyc) return false;} }
  return true; }
bool chk(int e);
inline int gval(const Con&c,int k,int s){ // tau^{-1}(sig(s))
  return G[INV[ev[c.ze[k]]]][G[ev[c.xe[k]]][s]]; }
bool check(const Con&c){
  int idx[4],cq=0; for(int k=0;k<c.m;k++) if(asg[c.xe[k]]&&asg[c.ze[k]]) idx[cq++]=k;
  if(cq==c.m){
    for(int s=0;s<D;s++){
      if(c.m==2){ if(gval(c,0,s)!=gval(c,1,s)) return false; }
      else { int a=gval(c,0,s),b=gval(c,1,s),x=gval(c,2,s),d=gval(c,3,s);
        if(!((a==b&&x==d)||(a==x&&b==d)||(a==d&&b==x))) return false; }
    } return true; }
  if(c.m==4&&cq==3){
    for(int s=0;s<D;s++){ int a=gval(c,idx[0],s),b=gval(c,idx[1],s),x=gval(c,idx[2],s);
      if(a!=b&&a!=x&&b!=x) return false; } }
  return true;
}
bool chk(int e){ for(int ci:econs[e]) if(!check(cons[ci])) return false; if(useTwin) for(int ti:etw[e]) if(!twok(tws[ti])) return false; return true; }
int missing(const Con&c,int&e){int n=0;for(int k=0;k<c.m;k++){if(!asg[c.xe[k]]){n++;e=c.xe[k];}if(!asg[c.ze[k]]){n++;e=c.ze[k];}}return n;}
// forced value for edge e in constraint c (exactly one edge missing); -1 if impossible
int forced(const Con&c,int e){
  int km=-1; for(int k=0;k<c.m;k++) if(c.xe[k]==e||c.ze[k]==e) km=k;
  array<uint8_t,6> h{}; bool used[6]={0,0,0,0,0,0};
  for(int s=0;s<D;s++){
    int v;
    if(c.m==2) v=gval(c,1-km,s);
    else { int o[3],t=0; for(int k=0;k<4;k++) if(k!=km) o[t++]=gval(c,k,s);
      if(o[0]==o[1]) v=o[2]; else if(o[0]==o[2]) v=o[1]; else if(o[1]==o[2]) v=o[0]; else return -1; }
    if(used[v]) return -1; used[v]=true; h[s]=v; }
  auto it=P2I.find(code(h)); if(it==P2I.end()) return -1; int hi=it->second;
  // tau^{-1} sig = h
  if(c.xe[km]==e) return MUL[ev[c.ze[km]]][hi];      // sig = tau*h  (apply h first then tau): MUL[a][b] = a o b
  else return MUL[ev[c.xe[km]]][INV[hi]];            // tau = sig*h^{-1}
}
// ---------- leaf evaluation ----------
int n; 
struct Sp{ u128 piv[128]; bool has[128];
  void clear(){memset(has,0,sizeof has);} 
  static int top(u128 v){u64 hi=v>>64; if(hi) return 127-__builtin_clzll(hi); return 63-__builtin_clzll((u64)v);} 
  bool add(u128 v){ while(v){int b=top(v); if(!has[b]){has[b]=true;piv[b]=v;return true;} v^=piv[b];} return false;}
  bool in(u128 v){ while(v){int b=top(v); if(!has[b]) return false; v^=piv[b];} return true;} };
static vector<u32> s2,s3; static vector<u32> a2,a3; static vector<int> head2,head3,nx2,nx3;
int minlog(const vector<u128>&Hc,const vector<u128>&Hs){ // min weight<=6 of v in ker Hc not in span Hs; 7 if none
  Sp sp; sp.clear(); for(auto r:Hs) sp.add(r);
  u32 syn[72]; for(int c=0;c<n;c++){u32 v=0;for(size_t r=0;r<Hc.size();r++) if((Hc[r]>>c)&1) v|=1u<<r; syn[c]=v;}
  auto B=[&](int c){return (u128)1<<c;};
  for(int a=0;a<n;a++) if(!syn[a]&&!sp.in(B(a))) return 1;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if(syn[a]==syn[b]&&!sp.in(B(a)|B(b))) return 2;
  const int T2=1<<13,T3=1<<17;
  s2.clear();a2.clear();head2.assign(T2,-1);nx2.clear();
  auto hsh=[&](u32 x,int T){return (u32)((x*2654435761u)>>7)&(T-1);};
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){u32 v=syn[a]^syn[b];int h=hsh(v,T2);s2.push_back(v);a2.push_back(a|b<<8);nx2.push_back(head2[h]);head2[h]=s2.size()-1;}
  auto vec2=[&](u32 a){return B(a&255)|B(a>>8);};
  for(int a=0;a<n;a++){u32 v=syn[a];for(int p=head2[hsh(v,T2)];p>=0;p=nx2[p]) if(s2[p]==v){u128 x=B(a)^vec2(a2[p]); if(!sp.in(x)) return 3;}}
  for(size_t i=0;i<s2.size();i++){u32 v=s2[i];for(int p=head2[hsh(v,T2)];p>=0;p=nx2[p]) if((size_t)p<i&&s2[p]==v){u128 x=vec2(a2[i])^vec2(a2[p]); if(!sp.in(x)) return 4;}}
  s3.clear();a3.clear();head3.assign(T3,-1);nx3.clear();
  auto vec3=[&](u32 a){return B(a&255)|B((a>>8)&255)|B(a>>16);};
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){u32 v=syn[a]^syn[b]^syn[c];
    for(int p=head2[hsh(v,T2)];p>=0;p=nx2[p]) if(s2[p]==v){u128 x=B(a)^B(b)^B(c)^vec2(a2[p]); if(!sp.in(x)) return 5;}
    s3.push_back(v);a3.push_back(a|b<<8|c<<16);}
  for(size_t i=0;i<s3.size();i++){u32 v=s3[i];int h=hsh(v,T3);
    for(int p=head3[h];p>=0;p=nx3[p]) if(s3[p]==v){u128 x=vec3(a3[i])^vec3(a3[p]); if(!sp.in(x)) return 6;}
    nx3.push_back(head3[h]);head3[h]=i;}
  return 7;
}
map<array<int,5>,long long> hist; long long leaves=0,nodes=0; long long leafcap,nodecap; long long rl,rn; int saved=0; string tag; int bestd=0; bool evalleaf=true;
void build(vector<u128>&HX,vector<u128>&HZ){
  HX.assign(5*D,0);HZ.assign(5*D,0);
  for(int sec=0;sec<2;sec++)for(int i=0;i<5;i++)for(int p=0;p<6;p++){int e=sec*30+i*6+p;int q=eq_[e];
    for(int s=0;s<D;s++){ u128 b=(u128)1<<(q*D+G[ev[e]][s]); (sec?HZ:HX)[i*D+s]|=b; } }
}
void leaf(){
  leaves++; rl++;
  if(!evalleaf) return;
  vector<u128> HX,HZ; build(HX,HZ);
  for(auto&a:HX)for(auto&b:HZ) if(__builtin_parityll((u64)(a&b))^__builtin_parityll((u64)((a&b)>>64))){fprintf(stderr,"COMMUTATION BUG\n");exit(3);}
  // monodromy group
  vector<char> in(NG,0); vector<int> q; in[P2I[code(G[0])]]=0; int id=-1; {array<uint8_t,6> e{};for(int i=0;i<D;i++)e[i]=i; id=P2I[code(e)];}
  in[id]=1;q.push_back(id); set<int> gens; for(int e=0;e<60;e++) gens.insert(ev[e]);
  for(size_t t=0;t<q.size();t++) for(int g:gens){int x=MUL[g][q[t]]; if(!in[x]){in[x]=1;q.push_back(x);}}
  int ord=q.size(); bool orb[6]={0}; for(int x:q) orb[G[x][0]]=1; int osz=0;for(int i=0;i<D;i++)osz+=orb[i];
  int blk3=0; if(D==6){ for(int m=0;m<64;m++){ if(__builtin_popcount(m)!=3||!(m&1)) continue; bool ok=true;
      for(int g:gens){int im=0;for(int i=0;i<6;i++) if(m>>i&1) im|=1<<G[g][i]; if(im!=m&&im!=(63^m)){ok=false;break;}} if(ok) blk3=1; } }
  Sp a,b; a.clear();b.clear(); int rx=0,rz=0; for(auto r:HX) rx+=a.add(r); for(auto r:HZ) rz+=b.add(r); int k=n-rx-rz;
  int dz=minlog(HX,HZ); int d=dz; if(dz>1){int dx=minlog(HZ,HX); d=min(dz,dx);}
  hist[{ord,osz==D,blk3,k,d}]++;
  bool evading = (osz==D)&&!blk3;
  if(d>=7 || (d>=6&&saved<40) || (d>bestd&&evading)){
    if(d>bestd&&evading) bestd=d;
    char fn[256]; sprintf(fn,"cand_%s_d%d_k%d_ord%d_%d.json",tag.c_str(),d,k,ord,saved++);
    FILE*f=fopen(fn,"w"); fprintf(f,"{\"name\":\"permlift_%s\",\"claimed_distance\":%d,",tag.c_str(),d);
    for(int sec=0;sec<2;sec++){auto&H=sec?HZ:HX; fprintf(f,"\"%s\":[",sec?"H_Z":"H_X"); for(size_t r=0;r<H.size();r++){fprintf(f,"%s[",r?",":"");for(int c=0;c<n;c++)fprintf(f,"%s%d",c?",":"",(int)((H[r]>>c)&1));fprintf(f,"]");} fprintf(f,"]%s",sec?"}":",");}
    fclose(f); fprintf(stderr,"saved %s (d=%d k=%d ord=%d trans=%d blk3=%d)\n",fn,d,k,ord,osz==D,blk3);
  }
}
bool stopflag=false; bool shuffleMode=false; bool timeup=false; double deadline=1e18;
void dfs(int nas){
  if(stopflag) return; nodes++; rn++; if((nodes&0xfffff)==0&&clock()>deadline){timeup=true;stopflag=true;return;}
  if(rn>nodecap||rl>=leafcap){stopflag=true;return;}
  if(nas==60){leaf();return;}
  // forced?
  int best=-1,bm=99;
  for(auto&c:cons){int e;int m=missing(c,e); if(m==1){ int v=forced(c,e); if(v<0) return; ev[e]=v;asg[e]=true; bool ok=chk(e); if(ok) dfs(nas+1); asg[e]=false; return; }
    if(m>=2&&m<bm){bm=m;best=e;} }
  if(best<0){for(int e=0;e<60;e++) if(!asg[e]){best=e;break;}}
  int e=best; vector<int> ord(NG); iota(ord.begin(),ord.end(),0); if(shuffleMode) shuffle(ord.begin(),ord.end(),rng);
  for(int v:ord){ ev[e]=v;asg[e]=true; bool ok=chk(e); if(ok) dfs(nas+1); asg[e]=false; if(stopflag) return; }
}
int main(int argc,char**argv){
  // args: D group mode(exh|samp) restarts leafcap nodecap seed [noeval]
  D=atoi(argv[1]); string gname=argv[2]; string mode=argv[3]; long long restarts=atoll(argv[4]); leafcap=atoll(argv[5]); nodecap=atoll(argv[6]); u64 seed=atoll(argv[7]); if(argc>8) evalleaf=false;
  rng.seed(seed); if(getenv("TL")) deadline=atof(getenv("TL"))*CLOCKS_PER_SEC; tag=gname+"_s"+to_string(seed); n=12*D;
  FILE*f=fopen("proto.txt","r"); for(int sec=0;sec<2;sec++)for(int i=0;i<5;i++)for(int p=0;p<6;p++){ if(fscanf(f,"%d",&supp[sec][i][p])!=1) return 1; eq_[sec*30+i*6+p]=supp[sec][i][p]; } fclose(f);
  // group
  vector<array<uint8_t,6>> gens; auto P=[&](initializer_list<int> l){array<uint8_t,6> p{};int i=0;for(int x:l)p[i++]=x;gens.push_back(p);};
  if(gname=="C2")P({1,0}); else if(gname=="C3")P({1,2,0}); else if(gname=="S3d3"){P({1,2,0});P({1,0,2});}
  else if(gname=="C4")P({1,2,3,0}); else if(gname=="V4"){P({1,0,3,2});P({2,3,0,1});} /* C2xC2 regular; added for the public package */ else if(gname=="C5")P({1,2,3,4,0});
  else if(gname=="C6")P({1,2,3,4,5,0}); else if(gname=="S3reg"){P({1,2,0,4,5,3});P({3,5,4,0,2,1});}
  else if(gname=="S6"){P({1,2,3,4,5,0});P({1,0,2,3,4,5});}
  else if(gname=="A6"){P({1,2,0,3,4,5});P({0,1,3,4,5,2});P({1,2,3,4,0,5});}
  else if(gname=="PSL25"){P({1,2,3,4,0,5});P({0,4,3,2,1,5});P({5,4,2,3,1,0});} // x+1, 4x, -1/x on F5 u {inf=5}
  else if(gname=="PGL25"){P({1,2,3,4,0,5});P({0,2,4,1,3,5});P({5,4,2,3,1,0});} // x+1, 2x, -1/x
  else if(gname=="C2wrS3"){P({1,0,2,3,4,5});P({2,3,4,5,0,1});P({2,3,0,1,4,5});}
  else if(gname=="S4d4"){P({1,2,3,0});P({1,0,2,3});} else if(gname=="S5d5"){P({1,2,3,4,0});P({1,0,2,3,4});}
  else return 2;
  { array<uint8_t,6> e{}; for(int i=0;i<D;i++) e[i]=i; G.push_back(e); P2I[code(e)]=0;
    for(size_t t=0;t<G.size();t++) for(auto&g:gens){ array<uint8_t,6> x{}; for(int i=0;i<D;i++) x[i]=g[G[t][i]]; if(!P2I.count(code(x))){P2I[code(x)]=G.size();G.push_back(x);} } }
  NG=G.size(); MUL.assign(NG,vector<uint16_t>(NG)); INV.assign(NG,0);
  for(int a=0;a<NG;a++)for(int b=0;b<NG;b++){array<uint8_t,6> x{};for(int i=0;i<D;i++)x[i]=G[a][G[b][i]]; int c=P2I[code(x)]; MUL[a][b]=c; if(c==0)INV[a]=b;}
  // constraints
  for(int i=0;i<5;i++)for(int j=0;j<5;j++){Con c;c.m=0;c.i=i;c.j=j; for(int p=0;p<6;p++)for(int r=0;r<6;r++) if(supp[0][i][p]==supp[1][j][r]){c.xe[c.m]=i*6+p;c.ze[c.m]=30+j*6+r;c.m++;}
    if(c.m==0) continue; if(c.m!=2&&c.m!=4) return 4; for(int k=0;k<c.m;k++){econs[c.xe[k]].push_back(cons.size());econs[c.ze[k]].push_back(cons.size());} cons.push_back(c);}
  useTwin=getenv("TWIN")!=NULL; twin2only=getenv("TWIN2")!=NULL; if(getenv("MINCYC")) minCyc=atoi(getenv("MINCYC"));
  for(int sec=0;sec<2;sec++)for(int a=0;a<12;a++)for(int b=a+1;b<12;b++){ Tw t; t.m=0; bool same=true;
    for(int i=0;i<5;i++){int pa=-1,pb=-1; for(int p=0;p<6;p++){if(supp[sec][i][p]==a)pa=p; if(supp[sec][i][p]==b)pb=p;}
      if((pa<0)!=(pb<0)){same=false;break;} if(pa>=0){t.ea[t.m]=sec*30+i*6+pa;t.eb[t.m]=sec*30+i*6+pb;t.m++;} }
    if(same){ for(int k=0;k<t.m;k++){etw[t.ea[k]].push_back(tws.size());etw[t.eb[k]].push_back(tws.size());} tws.push_back(t); fprintf(stderr,"twin sec%d q%d q%d deg%d\n",sec,a,b,t.m);} }
  // spanning tree (BFS): vertices 0..4 X, 5..9 Z, 10..21 qubits
  { bool seen[22]={0}; seen[0]=true; deque<int> dq{0}; memset(tree,0,sizeof tree);
    while(!dq.empty()){int v=dq.front();dq.pop_front(); for(int e=0;e<60;e++){int cv=(e/30)*5+(e%30)/6, qv=10+eq_[e]; int o=-1; if(cv==v)o=qv; else if(qv==v)o=cv; if(o>=0&&!seen[o]){seen[o]=true;tree[e]=true;dq.push_back(o);} } }
    int nt=0;for(int e=0;e<60;e++)nt+=tree[e]; if(nt!=21) return 5; }
  shuffleMode=(mode=="samp"); if(!shuffleMode){restarts=1;}
  double t0=clock();
  for(long long r=0;r<restarts;r++){ for(int e=0;e<60;e++){asg[e]=tree[e];ev[e]=0;} rl=rn=0; stopflag=false; if(timeup) break;
    bool ok=true; for(auto&c:cons) if(!check(c)) ok=false; if(ok) dfs(21); }
  printf("group %s |G|=%d D=%d n=%d mode=%s seed=%llu leaves=%lld nodes=%lld complete=%d timeup=%d time=%.1fs\n",gname.c_str(),NG,D,n,mode.c_str(),(unsigned long long)seed,leaves,nodes,(int)(!shuffleMode&&!stopflag),(int)timeup,(clock()-t0)/CLOCKS_PER_SEC);
  for(auto&kv:hist) printf("  monodromy_order=%d transitive=%d block3=%d k=%d d=%d : %lld\n",kv.first[0],kv.first[1],kv.first[2],kv.first[3],kv.first[4],kv.second);
}
