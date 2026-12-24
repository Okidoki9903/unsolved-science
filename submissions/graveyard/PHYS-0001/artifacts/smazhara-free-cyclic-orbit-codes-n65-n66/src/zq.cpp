// Exact decision of "free Z13 on M qubit orbits, Phi-ranks rX = rZ = 2, weight<=6, d>=7" by pair enumeration
// modulo the full symmetry group Z13^M x| (Z12 x S_M)  (per-block shifts, multipliers, block permutations).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef unsigned __int128 u128; typedef uint64_t u64;  typedef uint16_t u16; typedef uint8_t u8;
#ifndef M
#define M 5
#endif
#ifndef WMAX
#define WMAX 6
#endif
#ifndef N
#define N 13
#endif
const int DEG=N-1, FULL=(1<<N)-1, NQ=M*N, NPAR=1<<M, TSZ=1<<N;
int RX=2, RZ=2, KMIN=12, DMAX=1;
typedef uint64_t pm_t;
static inline int rot(int v,int t){ return ((v<<t)|(v>>(N-t)))&FULL; }
static inline int red(int v){ return (v&(1<<(N-1)))? v^FULL : v; }
u16 mulT[N][TSZ], canonRot[TSZ]; u8 canonT[TSZ]; struct CZ{u16 val; u8 t;} cz[TSZ];
vector<u16> bySize[WMAX+1], necks[WMAX+1];
struct Wd{ u16 m[M]; };
static inline int wpar(const Wd&w){int p=0; for(int b=0;b<M;b++) p|=(__builtin_popcount(w.m[b])&1)<<b; return p;}
static inline int wwt(const Wd&w){int p=0; for(int b=0;b<M;b++) p+=__builtin_popcount(w.m[b]); return p;}
static inline int wsupp(const Wd&w){int p=0; for(int b=0;b<M;b++) if(w.m[b]) p|=1<<b; return p;}
static inline u64 phi60(const Wd&w,int t){ u64 r=0; for(int b=0;b<M;b++) r|=(u64)red(rot(w.m[b],t))<<(DEG*b); return r;}
static inline u128 tou128(const Wd&w,int t=0){ u128 r=0; for(int b=0;b<M;b++) r|=(u128)rot(w.m[b],t)<<(N*b); return r;}
static inline Wd fromu128(u128 v){ Wd w; for(int b=0;b<M;b++) w.m[b]=(u16)((v>>(N*b))&FULL); return w;}
struct B60{ u64 piv[64]; int rk; void clear(){memset(piv,0,sizeof piv);rk=0;}
  bool add(u64 v){ while(v){int h=63-__builtin_clzll(v); if(piv[h]) v^=piv[h]; else{piv[h]=v;rk++;return true;}} return false;} };
struct B128{ u128 piv[NQ]; int rk; void clear(){memset(piv,0,sizeof piv);rk=0;}
  u128 reduce(u128 v) const { for(int i=NQ-1;i>=0&&v;i--) if((v>>i)&1){ if(piv[i]) v^=piv[i]; else return v;} return v;}
  bool add(u128 v){ v=reduce(v); if(!v) return false; int h=NQ-1; while(!((v>>h)&1)) h--; piv[h]=v; rk++; return true;} };
struct Gen{ Wd w; u8 par, wt; };
struct Rep{ u8 q[3]; u8 n; u8 blocks; u8 par; };
vector<Rep> reps;            // subsets of size 1..3, one per shift orbit
vector<u128> subMask;        // all subsets of size 0..3
pm_t orthT[NPAR];             // orthT[x] = set of pi with pi.x = 0
vector<pm_t> subs;            // all subspaces of F2^M as membership masks
static inline pm_t perpmask(pm_t setmask){ pm_t r=(NPAR==64)?~(pm_t)0:(((pm_t)1<<NPAR)-1); for(int x=0;x<NPAR;x++) if((setmask>>x)&1) r&=orthT[x]; return r;}
void init(){
  for(int m=1;m<N;m++) for(int v=0;v<TSZ;v++){int r=0; for(int i=0;i<N;i++) if((v>>i)&1) r|=1<<((i*m)%N); mulT[m][v]=r;}
  for(int v=0;v<TSZ;v++){ int best=v,btt=0; for(int t=1;t<N;t++) if(rot(v,t)<best){best=rot(v,t);btt=t;} canonRot[v]=best; canonT[v]=btt;
    int bv=1<<30,bt=0; for(int t=0;t<N;t++){int x=red(rot(v,t)); if(x<bv){bv=x;bt=t;}} cz[v].val=bv; cz[v].t=bt; }
  for(int v=0;v<TSZ;v++){int c=__builtin_popcount(v); if(c<=WMAX){bySize[c].push_back(v); if(canonRot[v]==v) necks[c].push_back(v);} }
  // reps
  for(int a=0;a<NQ;a++){ for(int b=a;b<NQ;b++){ for(int c=b;c<NQ;c++){
      // encode sizes: a only (b==a,c==a), a<b (c==b), a<b<c
      int n; if(b==a&&c==a) n=1; else if(b>a&&c==b) n=2; else if(b>a&&c>b) n=3; else continue;
      int q[3]={a,b,c}; int b0=a/N, mask=0, blocks=0; for(int i=0;i<n;i++){ if(q[i]/N==b0) mask|=1<<(q[i]%N); blocks|=1<<(q[i]/N);}
      if(canonRot[mask]!=mask) continue;
      Rep r; r.n=n; r.blocks=blocks; r.par=0; for(int i=0;i<n;i++) r.par^=1<<(q[i]/N); for(int i=0;i<3;i++) r.q[i]=q[i]; reps.push_back(r);
  }}}
  subMask.push_back(0);
  for(int a=0;a<NQ;a++) subMask.push_back((u128)1<<a);
  for(int a=0;a<NQ;a++) for(int b=a+1;b<NQ;b++) subMask.push_back(((u128)1<<a)|((u128)1<<b));
  for(int a=0;a<NQ;a++) for(int b=a+1;b<NQ;b++) for(int c=b+1;c<NQ;c++) subMask.push_back(((u128)1<<a)|((u128)1<<b)|((u128)1<<c));
  for(int x=0;x<NPAR;x++){pm_t r=0; for(int p=0;p<NPAR;p++) if(!(__builtin_popcount(p&x)&1)) r|=(pm_t)1<<p; orthT[x]=r;}
  // subspaces: closure of sets under xor, BFS
  set<pm_t> seen; vector<pm_t> q; seen.insert(1); q.push_back(1);
  for(size_t i=0;i<q.size();i++){ pm_t s=q[i]; for(int x=1;x<NPAR;x++) if(!((s>>x)&1)){ pm_t t=s; for(int y=0;y<NPAR;y++) if((s>>y)&1) t|=(pm_t)1<<(y^x); if(seen.insert(t).second) q.push_back(t);} }
  subs=q;
}
struct ClsB{ B60 b[NPAR]; pm_t present; Wd ug[NPAR][6]; int nu[NPAR];
  void build(const vector<Gen>&g){ present=0; for(auto&x:g){ if(!((present>>x.par)&1)){ b[x.par].clear(); nu[x.par]=0; present|=(pm_t)1<<x.par; } B60&B=b[x.par]; if(B.rk>=(RZ+1)*DEG || nu[x.par]>=6) continue;
      if(!B.add(phi60(x.w,0))) continue; for(int t=1;t<N;t++) B.add(phi60(x.w,t)); ug[x.par][nu[x.par]++]=x.w; } }
  int rank(pm_t sel,B60&B) const { B.clear(); pm_t m=sel&present; while(m){ int p=__builtin_ctzll(m); m&=m-1; const B60&C=b[p]; for(int i=0;i<M*DEG;i++) if(C.piv[i]){ B.add(C.piv[i]); } if(B.rk>=(RZ+1)*DEG) return RZ+1; } return B.rk/DEG; }
  pm_t parset(pm_t sel) const { return sel&present; } };
struct Scratch{ uint32_t stamp[8192]; uint32_t hkey[8192]; int hhead[8192]; vector<int> nxt; vector<u8> tt; uint32_t gen=0; int dblk=-1; size_t maxz=0;
  vector<Gen> g,g2; ClsB*c1=new ClsB,*c2=new ClsB; Wd cb1,cb2; bool cvalid=false, cok=false; int cdblk=-1;
  Scratch(){memset(stamp,0,sizeof stamp);} };
static inline void emit(vector<Gen>&g,const Rep&A,int ta,const Rep*B,int tb){
  Gen x; memset(&x,0,sizeof x);
  for(int i=0;i<A.n;i++){int q=A.q[i]; x.w.m[q/N]^=1<<((q%N+ta)%N);}
  if(B) for(int i=0;i<B->n;i++){int q=B->q[i]; x.w.m[q/N]^=1<<((q%N+tb)%N);}
  x.par=wpar(x.w); x.wt=wwt(x.w); if(x.wt) g.push_back(x);
}
// all low words Phi-orthogonal to a and b, modulo shift, as generators with parity (dead block handled analytically)
bool F(const Wd&a,const Wd&b,vector<Gen>&g,Scratch&S){
  g.clear(); uint32_t col[NQ]; int dead=0,nd=0;
  for(int bl=0;bl<M;bl++){ int c1=mulT[N-1][a.m[bl]], c2=mulT[N-1][b.m[bl]]; if(!c1&&!c2){dead|=1<<bl;nd++;}
    for(int i=0;i<N;i++) col[bl*N+i]=rot(c1,i)|((uint32_t)rot(c2,i)<<N); }
  S.dblk=dead; if(nd>DMAX) return false;
  if(S.nxt.size()<reps.size()){S.nxt.resize(reps.size()); S.tt.resize(reps.size());}
  S.gen++; vector<int> zero;
  for(int r=0;r<(int)reps.size();r++){ const Rep&R=reps[r]; if(R.blocks&dead) continue;
    uint32_t v=0; for(int i=0;i<R.n;i++) v^=col[R.q[i]];
    int v1=v&FULL, v2=v>>N; bool z1=(v1==0||v1==FULL), z2=(v2==0||v2==FULL);
    if(z1&&z2){ zero.push_back(r); continue; }
    uint32_t key; int t; if(!z1){ t=cz[v1].t; key=((uint32_t)cz[v1].val<<DEG)|red(rot(v2,t)); } else { t=cz[v2].t; key=cz[v2].val; }
    S.tt[r]=t; uint32_t h=(key*2654435761u)>>19;
    while(S.stamp[h]==S.gen && S.hkey[h]!=key) h=(h+1)&8191;
    if(S.stamp[h]!=S.gen){S.stamp[h]=S.gen;S.hkey[h]=key;S.hhead[h]=-1;}
    int same=-1; for(int j=S.hhead[h];j>=0;j=S.nxt[j]) if(reps[j].par==R.par){same=j;break;}
    if(same>=0) emit(g,reps[same],S.tt[same],&R,t);
    else { for(int j=S.hhead[h];j>=0;j=S.nxt[j]) emit(g,reps[j],S.tt[j],&R,t); S.nxt[r]=S.hhead[h]; S.hhead[h]=r; }
  }
  S.maxz=max(S.maxz,zero.size());
  { // zero group: entries (Z,t) for all t, plus the empty set (parity 0); heads per parity
    int head[NPAR]; for(int p=0;p<NPAR;p++) head[p]=-2; head[0]=-1; // -1 = empty set
    vector<int> hl; hl.push_back(-1);
    for(size_t i=0;i<zero.size();i++){ const Rep&Z=reps[zero[i]]; int hp=head[Z.par];
      if(hp==-2){ head[Z.par]=zero[i]; for(int h2:hl){ if(h2==-1) emit(g,Z,0,nullptr,0); else emit(g,Z,0,&reps[h2],0); } hl.push_back(zero[i]); for(int t=1;t<N;t++) emit(g,Z,0,&Z,t); }
      else if(hp==-1){ emit(g,Z,0,nullptr,0); }   // parity-0 zero set: the word itself (all shifts implied)
      else { for(int t=0;t<N;t++) emit(g,reps[hp],0,&Z,t); } } }
  // weight filter: symmetric differences always <= 6
  if(nd){ size_t n0=g.size(); for(size_t k=0;k<n0;k++) for(int O=dead;O;O=(O-1)&dead){ int c=__builtin_popcount(O); if(g[k].wt+c>WMAX) continue; Gen x=g[k]; for(int d=0;d<M;d++) if((O>>d)&1) x.w.m[d]=1; x.par^=O; x.wt+=c; g.push_back(x); }
    for(int d=0;d<M;d++) if((dead>>d)&1){ Gen x; memset(&x,0,sizeof x); x.w.m[d]=3; x.par=0; x.wt=2; g.push_back(x); } }
  return true;
}
static inline int phirank2(const Wd&a,const Wd&b){ B60 B; B.clear(); for(int t=0;t<N;t++){B.add(phi60(a,t));B.add(phi60(b,t));} return B.rk/DEG; }
struct Surv{ Wd a,b; pm_t P; };
struct Stats{ long long pairs=0,dep=0,dead2=0,deadA=0,deadB=0,noP=0,st2fail=0,surv=0,survP=0; 
  void add(const Stats&o){pairs+=o.pairs;dep+=o.dep;dead2+=o.dead2;deadA+=o.deadA;deadB+=o.deadB;noP+=o.noP;st2fail+=o.st2fail;surv+=o.surv;survP+=o.survP;} };
// fast per-P evaluation; returns rank (capped 3) and fills TZset
static int evalP(const ClsB&C,pm_t P,int dblk,B60&B,pm_t&TZset){ int r=C.rank(P,B); TZset=C.parset(P); for(int O=dblk;O;O=(O-1)&dblk) if(__builtin_popcount(O)<=WMAX && ((P>>O)&1)) TZset|=(pm_t)1<<O; return r; }
// ---------- slow exact path ----------
void lowker_span(const vector<u128>&rows,B128&span,vector<u128>&lowgens){
  B128 R; R.clear(); vector<u128> br; for(u128 r:rows){ u128 v=R.reduce(r); if(v){R.add(v); br.push_back(v);} }
  if(br.size()>64){fprintf(stderr,"rank>64\n");abort();}
  u64 syn[NQ]; for(int q=0;q<NQ;q++){u64 s=0; for(size_t i=0;i<br.size();i++) if((br[i]>>q)&1) s|=1ull<<i; syn[q]=s;}
  vector<pair<u64,int>> e; e.reserve(subMask.size()); int idx=0;
  e.push_back({0,idx++});
  for(int a=0;a<NQ;a++) e.push_back({syn[a],idx++});
  for(int a=0;a<NQ;a++) for(int b=a+1;b<NQ;b++) e.push_back({syn[a]^syn[b],idx++});
  for(int a=0;a<NQ;a++) for(int b=a+1;b<NQ;b++){u64 s=syn[a]^syn[b]; for(int c=b+1;c<NQ;c++) e.push_back({s^syn[c],idx++});}
  sort(e.begin(),e.end()); span.clear(); lowgens.clear();
  for(size_t i=0;i<e.size();){ size_t j=i+1; while(j<e.size()&&e[j].first==e[i].first){ u128 w=subMask[e[i].second]^subMask[e[j].second]; if(span.add(w)) lowgens.push_back(w); j++; } i=j; }
}
vector<u128> rowsFor(const Wd&a1,const Wd&a2,pm_t P){ vector<u128> rows; for(int t=0;t<N;t++){rows.push_back(tou128(a1,t));rows.push_back(tou128(a2,t));}
  pm_t T=perpmask(P); for(int x=1;x<NPAR;x++) if((T>>x)&1){ u128 r=0; for(int b=0;b<M;b++) if((x>>b)&1) r|=(u128)FULL<<(N*b); rows.push_back(r);} return rows; }
int phirankSpan(const B128&S){ B60 B; B.clear(); for(int i=0;i<NQ;i++) if(S.piv[i]) B.add(phi60(fromu128(S.piv[i]),0)); return B.rk/DEG; }
pm_t parsetSpan(const vector<u128>&gens){ pm_t s=0; for(u128 g:gens) s|=(pm_t)1<<wpar(fromu128(g)); return s; }
bool step3(const Surv&s,vector<u128>&HX,vector<u128>&HZ,int&k){
  vector<u128> rows=rowsFor(s.a,s.b,s.P); B128 SZ,SX; lowker_span(rows,SZ,HZ); lowker_span(HZ,SX,HX);
  B128 R; R.clear(); for(u128 r:rows) R.add(r);
  if(SX.rk!=R.rk) return false; for(u128 r:rows) if(SX.reduce(r)) return false;
  k=NQ-SX.rk-SZ.rk; return true;
}
void writeJson(const char*fn,const vector<u128>&HX,const vector<u128>&HZ,int k){ FILE*f=fopen(fn,"w"); fprintf(f,"{\"name\": \"Z_N x%d quasi-cyclic CSS [[%d,%d,>=%d]] weight<=%d\", \"claimed_distance\": %d,\n",M,NQ,k,WMAX+1,WMAX,WMAX+1);
  for(int s=0;s<2;s++){ const vector<u128>&H=s?HZ:HX; fprintf(f,"\"%s\": [",s?"H_Z":"H_X"); for(size_t i=0;i<H.size();i++){ fprintf(f,"%s[",i?",\n":""); for(int q=0;q<NQ;q++) fprintf(f,"%s%d",q?",":"",(int)((H[i]>>q)&1)); fprintf(f,"]"); } fprintf(f,"]%s\n",s?"":","); }
  fprintf(f,"}\n"); fclose(f); }
// X side from S_Z rows built by the fast path (one lister call); on success also low generators of S_Z
bool step3b(const vector<u128>&rows,const ClsB&C,pm_t P,pm_t TZ,vector<u128>&HX,vector<u128>&HZ,int&k){
  vector<u128> zr; pm_t mm=P&C.present; while(mm){ int p=__builtin_ctzll(mm); mm&=mm-1; for(int u=0;u<C.nu[p];u++) for(int t=0;t<N;t++) zr.push_back(tou128(C.ug[p][u],t)); }
  for(int x=1;x<NPAR;x++) if((TZ>>x)&1){ u128 r=0; for(int b=0;b<M;b++) if((x>>b)&1) r|=(u128)FULL<<(N*b); zr.push_back(r); }
  B128 SX; lowker_span(zr,SX,HX); B128 R; R.clear(); for(u128 r:rows) R.add(r);
  if(SX.rk!=R.rk) return false; for(u128 r:rows) if(SX.reduce(r)) return false;
  B128 SZ; lowker_span(rows,SZ,HZ); B128 Z2; Z2.clear(); for(u128 r:zr) Z2.add(r);
  if(SZ.rk!=Z2.rk){ fprintf(stderr,"internal: S_Z rank mismatch %d vs %d\n",SZ.rk,Z2.rk); abort(); }
  k=NQ-SX.rk-SZ.rk; return true; }
void testpair(const Wd&a1,const Wd&a2,Scratch&S,Stats&st,vector<Surv>&out){
  st.pairs++; B60 B;
  if(phirank2(a1,a2)<2){st.dep++;return;}
  if(!F(a1,a2,S.g,S)){st.dead2++;return;}
  pm_t P0=perpmask(((pm_t)1<<wpar(a1))|((pm_t)1<<wpar(a2)));
  S.c1->build(S.g);
  if(S.c1->rank(1u,B)>=RZ+1){st.deadA++;return;}
  if(S.c1->rank(P0,B)<RZ){st.deadB++;return;}
  int dblk=S.dblk; bool anyP=false,anyS=false; S.cvalid=false;
  for(pm_t P:subs){ if(P&~P0) continue; pm_t TZ; int r=evalP(*S.c1,P,dblk,B,TZ); if(r!=RZ) continue; anyP=true;
    if(RX==2&&RZ==2){
    const Wd*g1=nullptr,*g2=nullptr; { pm_t mm=P&S.c1->present; while(mm&&!g2){ int p=__builtin_ctzll(mm); mm&=mm-1; for(int u=0;u<S.c1->nu[p];u++){ const Wd&x=S.c1->ug[p][u]; if(!g1) g1=&x; else if(phirank2(*g1,x)==2){g2=&x;break;} } } }
    if(!g2){ fprintf(stderr,"internal: no b2\n"); abort(); }
    if(!(S.cvalid && !memcmp(&S.cb1,g1,sizeof(Wd)) && !memcmp(&S.cb2,g2,sizeof(Wd)))){ S.cb1=*g1; S.cb2=*g2; S.cvalid=true; int keep=S.dblk; S.cok=F(S.cb1,S.cb2,S.g2,S); S.dblk=keep; if(S.cok) S.c2->build(S.g2); }
    if(!S.cok) continue;
    pm_t L=perpmask(TZ); int r2=S.c2->rank(L,B); if(r2<2){fprintf(stderr,"internal: r2<2\n");abort();} if(r2!=2) continue; }
    vector<u128> HX,HZ; int k; if(!step3b(rowsFor(a1,a2,P),*S.c1,P,TZ,HX,HZ,k)) continue;
    anyS=true; st.survP++; out.push_back({a1,a2,P});
  }
  if(!anyP) st.noP++; else if(!anyS) st.st2fail++; else st.surv++;
}
// ---------- enumeration ----------
static inline u128 packW(const Wd&w){ u128 r=0; for(int b=0;b<M;b++) r=(r<<N)|w.m[b]; return r; }
static inline u128 Nform(Wd w,int Smask){ // free blocks -> necklace rep, S blocks -> joint rotation minimum
  for(int b=0;b<M;b++) if(!((Smask>>b)&1)) w.m[b]=canonRot[w.m[b]];
  int t=0; for(int b=0;b<M;b++) if(((Smask>>b)&1)&&w.m[b]){ t=canonT[w.m[b]]; break; }
  if(t) for(int b=0;b<M;b++) if((Smask>>b)&1) w.m[b]=rot(w.m[b],t);
  return packW(w); }
struct Hel{ u8 m; u8 pi[M]; u8 s[M]; };
vector<Wd> a1classes(){ vector<Wd> out; vector<u16> all; for(int c=0;c<=WMAX;c++) for(u16 v:necks[c]) all.push_back(v);
  function<void(int,int,Wd&)> rec=[&](int b,int rem,Wd&w){ if(b==M){ if(rem==WMAX) return; // weight 0
      // canonical: min over multipliers of sorted-desc necklace tuple
      array<u16,M> me; for(int i=0;i<M;i++) me[i]=w.m[i]; bool ok=true;
      for(int m=1;m<N&&ok;m++){ array<u16,M> x; for(int i=0;i<M;i++) x[i]=canonRot[mulT[m][w.m[i]]]; sort(x.begin(),x.end(),greater<u16>()); if(x<me) ok=false; }
      if(ok) out.push_back(w); return; }
    for(u16 v:all){ int c=__builtin_popcount(v); if(c>rem) continue; if(b>0&&v>w.m[b-1]) continue; w.m[b]=v; rec(b+1,rem-c,w);} };
  Wd w; rec(0,WMAX,w); return out; }
vector<Hel> stabOf(const Wd&a1){ vector<Hel> H; int S=wsupp(a1); int pi[M]; iota(pi,pi+M,0);
  do{ for(int m=1;m<N;m++){ Hel h; h.m=m; bool ok=true; for(int i=0;i<M&&ok;i++){ h.pi[i]=pi[i]; h.s[i]=0; int img=mulT[m][a1.m[pi[i]]];
        if((S>>i)&1){ if(!img){ok=false;break;} int t; for(t=0;t<N;t++) if(rot(img,t)==a1.m[i]) break; if(t==N) ok=false; else h.s[i]=t; } else if(img) ok=false; }
      if(ok) H.push_back(h); } }while(next_permutation(pi,pi+M));
  return H; }
static inline Wd applyH(const Hel&h,const Wd&w){ Wd r; for(int i=0;i<M;i++) r.m[i]=rot(mulT[h.m][w.m[h.pi[i]]],h.s[i]); return r; }
long long ipow(long long a,int e){long long r=1; while(e--) r*=a; return r;}
int main(int argc,char**argv){
  if(getenv("RZ")) RZ=atoi(getenv("RZ")); if(getenv("KMIN")) KMIN=atoi(getenv("KMIN")); string mode=argc>1?argv[1]:""; if(mode=="single") RX=1; DMAX=(M-RZ>RX)?RZ-1:M; init();
  fprintf(stderr,"N=%d RX=%d RZ=%d KMIN=%d DMAX=%d ",N,RX,RZ,KMIN,DMAX); fprintf(stderr,"M=%d WMAX=%d reps=%zu subs=%zu subsets=%zu\n",M,WMAX,reps.size(),subs.size(),subMask.size());
  mt19937_64 rng(12345);
  auto randWord=[&](){ Wd w; memset(&w,0,sizeof w); int wt=1+rng()%WMAX; int nbl=1+rng()%M; for(int i=0;i<wt;i++){ int b=rng()%nbl; int p=rng()%N; w.m[b]|=1<<p; } // random block relabel
      int perm[M]; iota(perm,perm+M,0); shuffle(perm,perm+M,rng); Wd r; for(int i=0;i<M;i++) r.m[i]=w.m[perm[i]]; return r; };
  if(mode=="selftest"){ int n=atoi(argv[2]); Scratch S; B60 B; long long cmp=0,bad=0,done=0,vcmp=0,vpos=0,rej=0;
    while(done<n){ Wd a=randWord(), b=randWord(); if(phirank2(a,b)<2) continue; if(!F(a,b,S.g,S)){rej++;continue;} done++; S.c1->build(S.g); pm_t P0=perpmask(((pm_t)1<<wpar(a))|((pm_t)1<<wpar(b)));
      for(pm_t P:subs){ if(P&~P0) continue; pm_t TZ; int r=evalP(*S.c1,P,S.dblk,B,TZ);
        vector<u128> rows=rowsFor(a,b,P),lg; B128 SZ; lowker_span(rows,SZ,lg); int rs=min(RZ+1,phirankSpan(SZ)); cmp++;
        bool ok=(r==rs)&&(perpmask(TZ)==perpmask(parsetSpan(lg)));
        if(ok&&r==RZ){ vector<u128> h1,h2,h3,h4; int k1=-1,k2=-1; Surv sv{a,b,P}; bool v1=step3(sv,h1,h2,k1), v2=step3b(rows,*S.c1,P,TZ,h3,h4,k2); vcmp++; if(v1) vpos++; if(v1!=v2||(v1&&k1!=k2)) ok=false; }
        if(!ok){ bad++; if(bad<10){ printf("MISMATCH fast r=%d slow r=%d P=%llx dead=%d a=",r,rs,(unsigned long long)P,S.dblk); for(int i=0;i<M;i++) printf("%x ",a.m[i]); printf(" b="); for(int i=0;i<M;i++) printf("%x ",b.m[i]); printf("\n"); } } } }
    printf("selftest: %lld pairs, %lld (pair,P) comparisons, %lld verdict comparisons (%lld positive), %lld mismatches, maxzero %zu\n",done,cmp,vcmp,vpos,bad,S.maxz); return bad!=0; }
  if(mode=="brute"){ int n=atoi(argv[2]); int bad=0;
    for(int it=0;it<n;it++){ Wd a=randWord(), b=randWord(); pm_t P0=perpmask(((pm_t)1<<wpar(a))|((pm_t)1<<wpar(b))); vector<pm_t> ps; for(pm_t P:subs) if(!(P&~P0)) ps.push_back(P); pm_t P=ps[rng()%ps.size()];
      vector<u128> rows=rowsFor(a,b,P),lg; B128 SZ; lowker_span(rows,SZ,lg);
      B128 R; R.clear(); vector<u128> br; for(u128 r:rows){u128 v=R.reduce(r); if(v){R.add(v);br.push_back(v);}}
      u64 syn[NQ]; for(int q=0;q<NQ;q++){u64 s=0; for(size_t i=0;i<br.size();i++) if((br[i]>>q)&1) s|=1ull<<i; syn[q]=s;}
      B128 BF; BF.clear(); long long nk=0; bool contained=true;
      function<void(int,int,u64,u128)> rec=[&](int start,int left,u64 s,u128 w){ if(w&&s==0){ nk++; if(SZ.reduce(w)) contained=false; BF.add(w);} if(!left) return; for(int q=start;q<NQ;q++) rec(q+1,left-1,s^syn[q],w|((u128)1<<q)); };
      rec(0,WMAX,0,0);
      bool ok=contained&&BF.rk==SZ.rk; if(!ok) bad++; printf("brute %d: kernel low words %lld, span dim brute %d vs mitm %d, %s\n",it,nk,BF.rk,SZ.rk,ok?"OK":"MISMATCH"); fflush(stdout); }
    return bad!=0; }
  if(mode=="run"){
    vector<Wd> cls=a1classes(); int lo=argc>2?atoi(argv[2]):0, hi=argc>3?atoi(argv[3]):(int)cls.size(); hi=min(hi,(int)cls.size());
    const char* tag=argc>4?argv[4]:"run";
    fprintf(stderr,"a1 classes: %zu\n",cls.size());
    long long Geff=ipow(N,M-1)*(N-1); for(int i=2;i<=M;i++) Geff*=i;
    // expected number of ordered orbit pairs
    long long cntB[1<<M]; for(int B=1;B<(1<<M);B++){ int nb=__builtin_popcount(B); // words with exact support B: compositions
      long long tot=0; function<void(int,int,long long)> rc=[&](int i,int rem,long long ways){ if(i==nb){tot+=ways;return;} for(int c=1;c<=rem-(nb-1-i);c++){ long long C=1; for(int j=0;j<c;j++) C=C*(N-j)/(j+1); rc(i+1,rem-c,ways*C);} }; rc(0,WMAX,1); cntB[B]=tot/N; }
    u128 expect=0; long long a1orbTotal=0; for(int B=1;B<(1<<M);B++){ a1orbTotal+=cntB[B]; for(int C=1;C<(1<<M);C++) if(__builtin_popcount(C)>=__builtin_popcount(B)) expect+=(u128)cntB[B]*cntB[C]; }
    u128 orbsum=0; long long a1orbsum=0; Stats tot; vector<Surv> allS; int nth=omp_get_max_threads(); vector<Scratch> SC(nth); long long found=0; size_t maxz=0;
    double t0=omp_get_wtime();
    for(int ci=lo;ci<hi;ci++){ double tc0=omp_get_wtime(); Wd a1=cls[ci]; int Sm=wsupp(a1), nb1=__builtin_popcount(Sm); vector<Hel> H=stabOf(a1);
      int nfree=M-nb1; a1orbsum+=Geff/((long long)H.size()*ipow(N,nfree));
      // generate a2 in N-form; first-level split for parallelism
      vector<pair<int,u16>> tops; { bool inS=Sm&1; for(int c=0;c<=WMAX;c++) for(u16 v: (inS?bySize[c]:necks[c])) tops.push_back({c,v}); }
      vector<vector<Wd>> lists(nth); vector<u128> osum(nth,0);
      #pragma omp parallel for schedule(dynamic,4)
      for(size_t ti=0;ti<tops.size();ti++){ int th=omp_get_thread_num(); Wd w; w.m[0]=tops[ti].second;
        function<void(int,int)> rec=[&](int b,int rem){ if(b==M){ if(rem==WMAX) return; int s2=wsupp(w); if(__builtin_popcount(s2)<nb1) return;
            u128 key=packW(w); if(Nform(w,Sm)!=key) return; long long cH=0; for(const Hel&h:H){ u128 k2=Nform(applyH(h,w),Sm); if(k2<key) return; if(k2==key) cH++; }
            int e=0; for(int i=0;i<M;i++) if(!((Sm>>i)&1) && !w.m[i]) e++; long long ps=cH*ipow(N,e); if(!(s2&Sm)) ps*=N;
            if(Geff%ps){fprintf(stderr,"orbit size not integral\n");abort();} osum[th]+=Geff/ps; lists[th].push_back(w); return; }
          bool inS=(Sm>>b)&1; for(int c=0;c<=rem;c++) for(u16 v:(inS?bySize[c]:necks[c])){ w.m[b]=v; rec(b+1,rem-c);} };
        rec(1,WMAX-tops[ti].first); }
      double tg=omp_get_wtime();
      vector<Wd> L; for(int t=0;t<nth;t++){ L.insert(L.end(),lists[t].begin(),lists[t].end()); orbsum+=osum[t]; }
      vector<Stats> sts(nth); vector<vector<Surv>> outs(nth);
      #pragma omp parallel for schedule(dynamic,256)
      for(size_t i=0;i<(getenv("NOTEST")?0:L.size());i++){ int th=omp_get_thread_num(); testpair(a1,L[i],SC[th],sts[th],outs[th]); }
      Stats st; vector<Surv> sv; for(int t=0;t<nth;t++){ st.add(sts[t]); sv.insert(sv.end(),outs[t].begin(),outs[t].end()); maxz=max(maxz,SC[t].maxz); }
      double tt2=omp_get_wtime();
      // slow exact step 3
      long long f=0;
      #pragma omp parallel for schedule(dynamic,8) reduction(+:f)
      for(size_t i=0;i<sv.size();i++){ vector<u128> HX,HZ; int k; bool ok3=step3(sv[i],HX,HZ,k); if(!ok3){fprintf(stderr,"internal: step3 disagrees with step3b\n"); abort();} if(k>=KMIN){ f++;
          #pragma omp critical
          { char fn[256]; snprintf(fn,sizeof fn,"cand_%s_%d_%zu.json",tag,ci,i); writeJson(fn,HX,HZ,k); printf("FOUND k=%d file %s\n",k,fn); fflush(stdout);} } }
      found+=f; tot.add(st);
      printf("class %d a1=",ci); for(int i=0;i<M;i++) printf("%x ",a1.m[i]); printf("|H|=%zu a2=%zu dep=%lld deadA=%lld deadB=%lld noP=%lld st2fail=%lld surv=%lld survP=%lld found=%lld tgen=%.1f ttest=%.1f t=%.0fs\n",H.size(),L.size(),st.dep,st.deadA,st.deadB,st.noP,st.st2fail,st.surv,st.survP,f,tg-tc0,tt2-tg,omp_get_wtime()-t0); fflush(stdout);
    }
    printf("TOTAL classes %d..%d pairs=%lld dep=%lld dead2=%lld deadA(block-even rank>=3)=%lld deadB(rank<2)=%lld noP=%lld st2fail=%lld surv=%lld survP=%lld FOUND=%lld maxzero=%zu time=%.0fs\n",lo,hi,tot.pairs,tot.dep,tot.dead2,tot.deadA,tot.deadB,tot.noP,tot.st2fail,tot.surv,tot.survP,found,maxz,omp_get_wtime()-t0);
    auto pr=[](u128 v){ string s; if(!v) s="0"; while(v){s+=char('0'+(int)(v%10)); v/=10;} reverse(s.begin(),s.end()); return s; };
    printf("ORBIT CHECK a1: sum over classes %lld, expected %lld (%s)\n",a1orbsum,a1orbTotal,(lo==0&&hi==(int)cls.size())?(a1orbsum==a1orbTotal?"MATCH":"MISMATCH"):"partial range");
    printf("ORBIT CHECK pairs: sum %s, expected %s (%s)\n",pr(orbsum).c_str(),pr(expect).c_str(),(lo==0&&hi==(int)cls.size())?(orbsum==expect?"MATCH":"MISMATCH"):"partial range");
    return 0; }
  if(mode=="single"){ vector<Wd> cls=a1classes(); Scratch S; B60 B; long long nP=0,nR=0,found=0,closed=0,rejD=0;
    for(size_t ci=0;ci<cls.size();ci++){ Wd a1=cls[ci]; if(!F(a1,a1,S.g,S)){rejD++;continue;} S.c1->build(S.g); pm_t P0=perpmask((pm_t)1<<wpar(a1));
      for(pm_t P:subs){ if(P&~P0) continue; nP++; pm_t TZ; int r=evalP(*S.c1,P,S.dblk,B,TZ); if(r!=RZ) continue; nR++;
        vector<u128> rows; for(int t=0;t<N;t++) rows.push_back(tou128(a1,t)); pm_t T=perpmask(P); for(int x=1;x<NPAR;x++) if((T>>x)&1){ u128 rr=0; for(int b=0;b<M;b++) if((x>>b)&1) rr|=(u128)FULL<<(N*b); rows.push_back(rr);}
        vector<u128> HX,HZ; int k; if(!step3b(rows,*S.c1,P,TZ,HX,HZ,k)) continue; closed++; if(k>=KMIN){ found++; char fn[256]; snprintf(fn,sizeof fn,"cand_single_%zu_%llx.json",ci,(unsigned long long)P); writeJson(fn,HX,HZ,k); printf("FOUND k=%d file %s\n",k,fn);} } }
    printf("SINGLE N=%d M=%d RZ=%d: a1 classes %zu (paper-dead by >DMAX dead blocks: %lld), (a1,P) tested %lld, with Z rank==RZ %lld, closed pairs %lld, FOUND(k>=%d)=%lld\n",N,M,RZ,cls.size(),rejD,nP,nR,closed,KMIN,found); return 0; }
  fprintf(stderr,"modes: single | selftest n | brute n | run [lo hi tag]\n"); return 2;
}
