// Independent exhaustive search: k-gamma_t-critical graphs of order Delta+k, delta>=2, odd k,
// using the Sohn et al. Lemma 5/9 structure at a max-degree vertex v=0.
// N(v) = 1..D, S = D+1 .. D+k-1 with perfect matching (D+1,D+2),(D+3,D+4),...
// Each x in N(v) has exactly one S-neighbour; class sizes = composition of D into k-1 positive parts.
// All 2^C(D,2) graphs inside N(v) enumerated. Generic brute force for gamma_t.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int n,k,D;
uint32_t nb[32];
int subs[200000][8]; int nsub;
static int has_tds_size(int r, uint32_t alive){
  // any r-subset of alive vertices totally dominating alive (neighbourhoods restricted to alive)
  int idx[32], m=0; for(int i=0;i<n;i++) if(alive>>i&1) idx[m++]=i;
  int c[16]; for(int i=0;i<r;i++) c[i]=i;
  while(1){
    uint32_t dom=0; for(int i=0;i<r;i++) dom|=nb[idx[c[i]]];
    if((dom&alive)==alive) return 1;
    int i=r-1; while(i>=0 && c[i]==m-r+i) i--; if(i<0) break; c[i]++; for(int j=i+1;j<r;j++) c[j]=c[j-1]+1;
  }
  return 0;
}
int main(int argc,char**argv){
  k=atoi(argv[1]); D=atoi(argv[2]); n=D+k; int t=k-1; long found=0, tested=0;
  int pairs[64][2], np=0; for(int a=1;a<=D;a++) for(int b=a+1;b<=D;b++){pairs[np][0]=a;pairs[np][1]=b;np++;}
  // enumerate compositions of D into t positive parts
  int comp[16]; for(int i=0;i<t;i++) comp[i]=1; comp[t-1]=D-(t-1);
  if(D<t){printf("k=%d D=%d: NONE (D<k-1)\n",k,D);return 0;}
  // iterate compositions via recursion-free approach: enumerate all vectors
  int cnt=0;
  int cvec[16];
  // simple odometer over parts 0..t-2 each 1..D, last determined
  for(int i=0;i<t-1;i++) cvec[i]=1;
  uint32_t full=(n==32)?0xffffffffu:((1u<<n)-1);
  while(1){
    int s=0; for(int i=0;i<t-1;i++) s+=cvec[i]; int last=D-s;
    if(last>=1){
      cvec[t-1]=last; cnt++;
      int cls[32]; int p=1; for(int j=0;j<t;j++) for(int q=0;q<cvec[j];q++) cls[p++]=D+1+j;
      for(long mask=0; mask < (1L<<np); mask++){
        for(int i=0;i<n;i++) nb[i]=0;
        for(int x=1;x<=D;x++){ nb[0]|=1u<<x; nb[x]|=1u; nb[x]|=1u<<cls[x]; nb[cls[x]]|=1u<<x; }
        for(int j=0;j<t;j+=2){ int a=D+1+j,b=D+2+j; nb[a]|=1u<<b; nb[b]|=1u<<a; }
        for(int e=0;e<np;e++) if(mask>>e&1){ int a=pairs[e][0],b=pairs[e][1]; nb[a]|=1u<<b; nb[b]|=1u<<a; }
        int ok=1; for(int i=1;i<n;i++) if(__builtin_popcount(nb[i])>D || __builtin_popcount(nb[i])<2){ok=0;break;}
        if(!ok) continue;
        tested++;
        if(has_tds_size(k-1, full)) continue; // gamma_t <= k-1
        // gamma_t == k? (S plus x) -- check explicitly
        if(!has_tds_size(k, full)) { printf("weird gamma>k\n"); continue; }
        for(int u=0;u<n && ok;u++){ uint32_t al=full&~(1u<<u);
          // isolated check
          for(int i=0;i<n;i++) if(i!=u && !(nb[i]&al)) {ok=0;break;}
          if(!ok) break;
          if(!has_tds_size(k-1, al)) ok=0; }
        if(ok){ found++; if(getenv("ALL")||found<=3){ printf("sol comp=("); for(int j=0;j<t;j++) printf("%d ",cvec[j]); printf(") edges:"); for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(nb[a]>>b&1) printf(" %d-%d",a,b); printf("\n"); } }
      }
    }
    int i=0; while(i<t-1){ cvec[i]++; if(cvec[i]<=D) break; cvec[i]=1; i++; } if(i==t-1) break;
    if(t==1) break;
  }
  printf("k=%d D=%d: compositions=%d graphs(deg-ok)=%ld labelled solutions=%ld\n",k,D,cnt,tested,found);
}
