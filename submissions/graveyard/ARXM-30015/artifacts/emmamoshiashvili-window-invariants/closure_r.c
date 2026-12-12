// All-lengths closure check of a window invariant for the block-count game of G_4  (rebuild of closure_w.c).
// Line = tokens B X B X B ... (blocks 0..3, open-even flags 0/1), fresh (all 1) far left and far right.
// Invariant: every block-aligned window of w separators (2w+1 tokens) is in W (W must be down-closed).
// Searches for: a line in the invariant + a Player 1 move (4 units from a stretch, >=1 at each end) such that
// EVERY separator of the stretch is bad for Player 2 (fused block > 3, or a new window outside W).
//
// Difference from closure_w.c: a fused window is tested at the moment its last token is read.  All w+1 fused
// windows that complete at one block span the same 2w+3 line tokens, so the scan keeps only 2w+1 post tokens
// (instead of 4w+2) plus one "still needs a bad window" bit per recent stretch separator.
// State (always just after a block): pre ages 0..2w-2, post ages 0..2w, need bits (w), phase, used.  64-bit key, w <= 8.
// A counterexample is reported as soon as the stretch is over and no separator still needs a bad window; the tail back to
// fresh comes from a precomputed table (dist/nxt).  At most one counterexample is reported per scan state.
// usage: closure_r w Wbitmap [maxstates_millions]
// prints CLOSED or CEX v:r v:r ... (tokens after the fresh prefix, first is a separator), then states=N
// env NCEX=k: print up to k counterexamples (one CEX line each).  env BG=0 (test variant): line empty far away.  env TOTAL: test variant, units removed per move.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8;
static int w, WL, TOT=4, BG=1, NCEX=1, nfound=0; static u8 *Wb; static u64 MAXS, CAPS;
static inline int inW(const int *t){ u32 c=0; for(int i=0;i<WL;i++) c = (i&1) ? (c<<1)|t[i] : (c<<2)|t[i]; return (Wb[c>>3]>>(c&7))&1; }
static u8 *dist, *nxt;      // per pre-history (ages 0..2w-2): steps to all-fresh through W windows (255 = never), best next (x | b<<1)
static inline u32 hcode(const int *pre){ u32 c=0; for(int a=2*w-2;a>=0;a--) c = (a&1) ? (c<<1)|pre[a] : (c<<2)|pre[a]; return c; }   // oldest..newest
static u64 *keys; static u32 *par_; static u8 *tok_; static u32 *tab; static u64 tabmask, ns=0;
static inline u64 hsh(u64 k){ k^=k>>33; k*=0xff51afd7ed558ccdull; k^=k>>33; k*=0xc4ceb9fe1a85ec53ull; k^=k>>33; return k; }
static void grow(void){ CAPS*=2; if(CAPS>MAXS) CAPS=MAXS; keys=realloc(keys,CAPS*8); par_=realloc(par_,CAPS*4); tok_=realloc(tok_,CAPS);
  u64 ts=1; while(ts<2*CAPS) ts<<=1; free(tab); tab=malloc(ts*4); if(!keys||!par_||!tok_||!tab){ fprintf(stderr,"malloc failed\n"); exit(1); }
  memset(tab,0xff,ts*4); tabmask=ts-1; for(u64 j=0;j<ns;j++){ u64 i=hsh(keys[j])&tabmask; while(tab[i]!=0xffffffffu) i=(i+1)&tabmask; tab[i]=(u32)j; } }
static long insert(u64 k, u32 parent, u8 tok){ u64 i=hsh(k)&tabmask; while(tab[i]!=0xffffffffu){ if(keys[tab[i]]==k) return -1; i=(i+1)&tabmask; }
  if(ns>=CAPS){ if(CAPS>=MAXS){ printf("OUT_OF_MEMORY\nstates=%llu\n",(unsigned long long)ns); exit(2); }
    grow(); i=hsh(k)&tabmask; while(tab[i]!=0xffffffffu) i=(i+1)&tabmask; }
  tab[i]=(u32)ns; keys[ns]=k; par_[ns]=parent; tok_[ns]=tok; return (long)ns++; }
typedef struct { int pre[20], post[20]; int need, phase, used; } St;      // arrays indexed by AGE (0 = newest token, a block)
static u64 pack(const St*s){ u64 k=0;
  for(int a=0;a<2*w;a++)  k = (a&1) ? (k<<1)|(u64)s->pre[a]  : (k<<2)|(u64)s->pre[a];
  for(int a=0;a<=2*w;a++) k = (a&1) ? (k<<1)|(u64)s->post[a] : (k<<2)|(u64)s->post[a];
  k=(k<<w)|(u64)s->need; k=(k<<2)|(u64)s->phase; k=(k<<2)|(u64)s->used; return k; }
static void unpack(u64 k, St*s){ s->used=k&3; k>>=2; s->phase=k&3; k>>=2; s->need=(int)(k&((1u<<w)-1)); k>>=w;
  for(int a=2*w;a>=0;a--){ if(a&1){ s->post[a]=k&1; k>>=1; } else { s->post[a]=k&3; k>>=2; } }
  for(int a=2*w-1;a>=0;a--){ if(a&1){ s->pre[a]=k&1; k>>=1; } else { s->pre[a]=k&3; k>>=2; } } }
int main(int argc,char**argv){ if(argc<3){ fprintf(stderr,"usage: closure_r w Wbitmap [maxstates_millions]\n"); return 1; }
  w=atoi(argv[1]); WL=2*w+1; if(w<1||w>8){ fprintf(stderr,"w must be 1..8\n"); return 1; }
  u64 nb=((u64)1<<(3*w+2)); Wb=malloc(nb/8+1); FILE*f=fopen(argv[2],"rb"); if(!f||fread(Wb,1,nb/8,f)!=nb/8){ fprintf(stderr,"bad W file\n"); return 1; } fclose(f);
  MAXS=(argc>3?atoll(argv[3]):40)*1000000ull; if(getenv("TOTAL")) TOT=atoi(getenv("TOTAL")); if(getenv("BG")) BG=atoi(getenv("BG")); if(getenv("NCEX")) NCEX=atoi(getenv("NCEX"));   // TOTAL != 4 is a test variant only
  CAPS = MAXS<(1u<<16) ? MAXS : (1u<<16); u64 ts=1; while(ts<2*CAPS) ts<<=1; tabmask=ts-1;
  keys=malloc(CAPS*8); par_=malloc(CAPS*4); tok_=malloc(CAPS); tab=malloc(ts*4); if(!keys||!par_||!tok_||!tab){ fprintf(stderr,"malloc failed\n"); return 1; } memset(tab,0xff,ts*4);
  { u32 nh=1u<<(3*w-1); dist=malloc(nh); nxt=malloc(nh); memset(dist,255,nh); int pr[20]; for(int a=0;a<2*w-1;a++) pr[a]=BG; dist[hcode(pr)]=0;
    for(int ch=1; ch; ){ ch=0; for(u32 c=0;c<nh;c++){ u32 q=c; for(int a=0;a<=2*w-2;a++){ if(a&1){ pr[a]=q&1; q>>=1; } else { pr[a]=q&3; q>>=2; } }
        for(int x=0;x<=1;x++) for(int b=0;b<=3;b++){ int win[20], np[20]; for(int i=0;i<WL-2;i++) win[i]=pr[WL-3-i]; win[WL-2]=x; win[WL-1]=b; if(!inW(win)) continue;
          np[0]=b; np[1]=x; for(int a=0;a<2*w-3;a++) np[a+2]=pr[a]; u32 d=dist[hcode(np)]; if(d<254 && d+1<dist[c]){ dist[c]=(u8)(d+1); nxt[c]=(u8)(x|(b<<1)); ch=1; } } } } }
  St s0; memset(&s0,0,sizeof s0); for(int a=0;a<=2*w;a++){ s0.post[a]=BG; if(a<2*w-1) s0.pre[a]=BG; }
  insert(pack(&s0),0xffffffffu,0);
  for(u64 head=0; head<ns; head++){ St s; unpack(keys[head],&s);
    for(int x=0;x<=1;x++){ int rxhi = s.phase==0 ? (x<TOT-1?x:TOT-1) : s.phase==1 ? (x<TOT-s.used?x:TOT-s.used) : 0;
      for(int rx=0;rx<=rxhi;rx++){ int ph1=s.phase, us1=s.used+rx;
        if(s.phase==0 && rx>=1) ph1=1; else if(s.phase==1 && rx>=1 && us1==TOT) ph1=2;
        int inx = (s.phase==1) || (s.phase==0 && rx>=1);                    // separator x lies in the stretch
        for(int b=0;b<=3;b++){ int rbhi = ph1==0 ? (b<TOT-1?b:TOT-1) : ph1==1 ? (b<TOT-us1?b:TOT-us1) : 0;
          for(int rb=0;rb<=rbhi;rb++){ int ph2=ph1, us2=us1+rb;
            if(ph1==0 && rb>=1) ph2=1; else if(ph1==1 && rb>=1 && us2==TOT) ph2=2;
            int tpre[24], tpost[24]; tpre[0]=b; tpre[1]=x; tpost[0]=b-rb; tpost[1]=x-rx;
            for(int a=0;a<2*w;a++) tpre[a+2]=s.pre[a];
            for(int a=0;a<=2*w;a++) tpost[a+2]=s.post[a];
            int win[20]; for(int i=0;i<WL;i++) win[i]=tpre[WL-1-i];          // oldest..newest
            if(!inW(win)) continue;
            int need=(s.need<<1)|inx;                                        // bit i <-> separator at age 2i+1
            for(int i=0;i<=w;i++) if((need>>i)&1){ int a=2*i+1, N=tpost[a+1]+tpost[a]+tpost[a-1];
              if(N>3){ need&=~(1<<i); continue; }
              int m=0; for(int g=2*w+2;g>=a+2;g--) win[m++]=tpost[g]; win[m++]=N; for(int g=a-2;g>=0;g--) win[m++]=tpost[g];
              if(!inW(win)) need&=~(1<<i); }
            if((need>>w)&1) continue;                                         // that separator has a good fusion
            St n; n.need=need; n.phase=ph2; n.used = ph2==1 ? us2 : 0;
            for(int a=0;a<2*w;a++) n.pre[a]=tpre[a];
            n.pre[2*w-1]=0;                                                   // the oldest stored separator is never read again
            for(int a=0;a<=2*w;a++) n.post[a]=tpost[a];
            if(dist[hcode(n.pre)]==255) continue;                             // the line can never return to fresh
            if(ph2==2 && need==0){                                            // every stretch separator is bad: counterexample
              static u8 path[1000000]; int L=0; u32 q=(u32)head; while(par_[q]!=0xffffffffu){ path[L++]=tok_[q]; q=par_[q]; }
              printf("CEX"); for(int i=L-1;i>=0;i--) printf(" %d:%d %d:%d",path[i]&1,(path[i]>>1)&1,(path[i]>>2)&3,(path[i]>>4)&3);
              printf(" %d:%d %d:%d",x,rx,b,rb);
              int pr[20]; for(int a=0;a<2*w-1;a++) pr[a]=n.pre[a];
              for(u32 c=hcode(pr); dist[c]>0; c=hcode(pr)){ int xx=nxt[c]&1, bb=nxt[c]>>1; printf(" %d:0 %d:0",xx,bb); for(int a=2*w-2;a>=2;a--) pr[a]=pr[a-2]; pr[0]=bb; pr[1]=xx; }
              for(int i=0;i<2*w;i++) printf(" %d:0",BG);
              printf("\n"); if(++nfound>=NCEX){ printf("states=%llu\n",(unsigned long long)ns); return 0; }
              goto next_head; }
            insert(pack(&n),(u32)head,(u8)(x|(rx<<1)|(b<<2)|(rb<<4)));
          } } } }
    next_head: ;
  }
  if(!nfound) printf("CLOSED\n"); printf("states=%llu\n",(unsigned long long)ns); return 0; }
