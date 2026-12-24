// DFS over cyclic-group voltage assignments of a monomial protograph, with exact screen for logicals of weight<=6
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static inline int pc(u128 v){return __builtin_popcountll((uint64_t)v)+__builtin_popcountll((uint64_t)(v>>64));}
static inline int lead(u128 v){uint64_t h=(uint64_t)(v>>64); if(h) return 127-__builtin_clzll(h); return 63-__builtin_clzll((uint64_t)v);}
#define HB 17
#define HS (1<<HB)
typedef struct { uint64_t syn; u128 x; int next; } ent;
static ent *E=0; static int *head=0; static int *shead=0;
#define SB 13
// screen: min weight (<=6) of vector in ker(chk) not in span(stab); 99 if none. n = Q*L, qubit index = orbit*L+shift. Exact min.
static int screen(int n,int L,int m,const u128*chk,int ms,const u128*stab){
  u128 basis[128]; char has[128]; memset(has,0,sizeof(has));
  for(int r=0;r<ms;r++){u128 v=stab[r]; while(v){int l=lead(v); if(has[l]) v^=basis[l]; else {has[l]=1;basis[l]=v;break;}}}
  uint64_t col[128];
  for(int c=0;c<n;c++) col[c]=0;
  for(int r=0;r<m;r++){u128 v=chk[r]; while(v){int l=lead(v); col[l]|=1ULL<<r; v^=(u128)1<<l;}}
  int best=99,ne=0;
  memset(shead,-1,sizeof(int)<<SB);
  #define TEST(e,xx) if(E[e].syn==syn && !(E[e].x & (xx))){ u128 z=E[e].x^(xx); if(z){ u128 v=z; while(v){int l=lead(v); if(!has[l])break; v^=basis[l];} if(v){int w=pc(z); if(w<best)best=w;} } }
  #define SPROC(S,X) { uint64_t syn=(S); u128 x=(X); uint32_t h=(uint32_t)((syn*0x9E3779B97F4A7C15ULL)>>(64-SB)); \
     for(int e=shead[h];e>=0;e=E[e].next){ TEST(e,x) } \
     E[ne].syn=syn;E[ne].x=x;E[ne].next=shead[h];shead[h]=ne;ne++; }
  SPROC(0,(u128)0)
  for(int a=0;a<n;a++) SPROC(col[a],(u128)1<<a)
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) SPROC(col[a]^col[b],((u128)1<<a)|((u128)1<<b))
  if(best<=4) return best;
  // big table with all subsets of size<=3
  memset(head,-1,sizeof(int)*HS);
  int n2=ne;
  for(int e=0;e<n2;e++){uint32_t h=(uint32_t)((E[e].syn*0x9E3779B97F4A7C15ULL)>>(64-HB)); E[e].next=head[h];head[h]=e;}
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){uint64_t s2=col[a]^col[b];u128 x2=((u128)1<<a)|((u128)1<<b);for(int c=b+1;c<n;c++){
     uint64_t syn=s2^col[c]; uint32_t h=(uint32_t)((syn*0x9E3779B97F4A7C15ULL)>>(64-HB)); E[ne].syn=syn;E[ne].x=x2|((u128)1<<c);E[ne].next=head[h];head[h]=ne;ne++; }}
  // queries: x={a,b,c}, a = orbit o shift 0, b<c both >= o*L, != a  (canonical by cyclic symmetry)
  for(int a=0;a<n;a+=L)for(int b=a+1;b<n;b++){uint64_t s2=col[a]^col[b];u128 x2=((u128)1<<a)|((u128)1<<b);for(int c=b+1;c<n;c++){
     uint64_t syn=s2^col[c]; u128 x=x2|((u128)1<<c); uint32_t h=(uint32_t)((syn*0x9E3779B97F4A7C15ULL)>>(64-HB));
     for(int e=head[h];e>=0;e=E[e].next){ TEST(e,x) } }}
  return best;
}
// problem description
static int L,Q,MX,MZ,NV;            // NV free variables
static int nxe,nze;                  // number of entries
static int xe_row[64],xe_col[64],xe_var[64]; // var index or -1 (fixed 0)
static int ze_row[64],ze_col[64],ze_var[64];
static int ncons_at[64]; static int cons_at[64][32];  // constraints completing at depth t
static int cons_n[64]; static int cons_xv[64][8],cons_zv[64][8];
static int val[64];
static long hist[100]; static long nleaf; static long leaflimit=0;
void set_limit(long x){leaflimit=x;} static int *outbuf; static long nout,outcap; static int keep_min;
static inline int V(int v){return v<0?0:val[v];}
static int cons_ok(int k){
  int cnt[16]; memset(cnt,0,sizeof(int)*L);
  for(int t=0;t<cons_n[k];t++){int d=(V(cons_xv[k][t])-V(cons_zv[k][t])+L)%L; cnt[d]^=1;}
  for(int d=0;d<L;d++) if(cnt[d]) return 0; return 1;
}
static void leaf(void){
  u128 hx[64],hz[64]; int n=Q*L;
  for(int r=0;r<MX*L;r++)hx[r]=0; for(int r=0;r<MZ*L;r++)hz[r]=0;
  for(int e=0;e<nxe;e++){int a=V(xe_var[e]); for(int s=0;s<L;s++) hx[xe_row[e]*L+s]|=(u128)1<<(xe_col[e]*L+(a+s)%L);}
  for(int e=0;e<nze;e++){int a=V(ze_var[e]); for(int s=0;s<L;s++) hz[ze_row[e]*L+s]|=(u128)1<<(ze_col[e]*L+(a+s)%L);}
  nleaf++;
  int dx=screen(n,L,MZ*L,hz,MX*L,hx); int r=dx;
  if(dx>=keep_min){int dz=screen(n,L,MX*L,hx,MZ*L,hz); if(dz<r)r=dz;}
  hist[r]++;
  if(r>=keep_min && nout<outcap){ outbuf[nout*(NV+1)]=r; for(int v=0;v<NV;v++) outbuf[nout*(NV+1)+1+v]=val[v]; nout++; }
}
static void dfs(int t){
  if(leaflimit && nleaf>=leaflimit) return;
  if(t==NV){leaf();return;}
  for(int v=0;v<L;v++){ val[t]=v; int ok=1; for(int i=0;i<ncons_at[t]&&ok;i++) ok=cons_ok(cons_at[t][i]); if(ok) dfs(t+1); }
}
// desc: packed ints. prefix: fixed values for first npre vars (checked).
long run(const int*desc,const int*prefix,int npre,int keepmin,int*out,long cap,long*hist_out,int count_only){
  if(!E){E=malloc(sizeof(ent)*400000);head=malloc(sizeof(int)*HS);shead=malloc(sizeof(int)<<SB);}
  const int*p=desc; L=*p++;Q=*p++;MX=*p++;MZ=*p++;NV=*p++;
  nxe=*p++; for(int e=0;e<nxe;e++){xe_row[e]=*p++;xe_col[e]=*p++;xe_var[e]=*p++;}
  nze=*p++; for(int e=0;e<nze;e++){ze_row[e]=*p++;ze_col[e]=*p++;ze_var[e]=*p++;}
  int nc=*p++; for(int k=0;k<nc;k++){cons_n[k]=*p++; for(int t=0;t<cons_n[k];t++){cons_xv[k][t]=*p++;cons_zv[k][t]=*p++;}}
  for(int t=0;t<NV;t++){ncons_at[t]=*p++; for(int i=0;i<ncons_at[t];i++)cons_at[t][i]=*p++;}
  memset(hist,0,sizeof(hist)); nleaf=0; nout=0; outcap=cap; outbuf=out; keep_min=keepmin;
  for(int t=0;t<npre;t++){ val[t]=prefix[t]; for(int i=0;i<ncons_at[t];i++) if(!cons_ok(cons_at[t][i])) return 0; }
  if(count_only){ // count leaves only
    // simple iterative count via recursion without leaf eval
    long cnt=0; int t=npre; int st[64]; if(npre==NV){return 1;} st[t]=-1;
    while(t>=npre){ st[t]++; if(st[t]>=L){t--;continue;} val[t]=st[t]; int ok=1; for(int i=0;i<ncons_at[t]&&ok;i++) ok=cons_ok(cons_at[t][i]); if(!ok)continue; if(t==NV-1){cnt++;} else {t++;st[t]=-1;} }
    return cnt;
  }
  dfs(npre);
  for(int i=0;i<100;i++)hist_out[i]=hist[i];
  return nout;
}
