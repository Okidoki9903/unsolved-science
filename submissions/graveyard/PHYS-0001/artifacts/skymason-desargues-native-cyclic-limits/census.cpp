#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
int N; vector<int> opts; int deg[16],rows[16]; long long table[2][2][16]; int maxs[2][2];
int rank2() {
    int piv[16]={},k=0;
    for(int i=0;i<N;i++) {unsigned x=rows[i];
        while(x) {int j=31-__builtin_clz(x); if(!piv[j]) {piv[j]=x;k++;break;}x^=piv[j];}
    }return k;
}
void dfs(int i,int s) {
    if(i==N) {
        int col[16]={}; bool dup=false;
        for(int r=0;r<N;r++){unsigned x=rows[r];while(x){int j=__builtin_ctz(x);x&=x-1;col[j]|=1<<r;}}
        for(int k=0;k<N;k++)for(int j=0;j<k;j++)if(col[k]==col[j])dup=true;
        if(dup)return;
        unsigned v=rows[0],p;do{p=v;for(int r=1;r<N;r++)if(v&rows[r])v|=rows[r];}while(p!=v);
        int connected=(v==((1u<<N)-1u));
        int four=0;for(int r=0;r<N;r++)for(int t=0;t<r;t++)if(__builtin_popcount(rows[r]&rows[t])>1)four=1;
        int nul=N-rank2();table[connected][four][nul]+=1;
        if(nul>maxs[connected][four]) {maxs[connected][four]=nul;
            printf("example %d %d %d %d",N,connected,four,nul);
            for(int j=0;j<N;j++)printf(" %d",rows[j]);
            puts("");fflush(stdout);}
        return;
    }
    int ok=0,must=0;
    for(int j=0;j<N;j++) { if(deg[j]<3)ok|=1<<j;
        if(N-i==3-deg[j])must|=1<<j; }
    if(__builtin_popcount((unsigned)must)>3)return;
    for(int k=s;k<(int)opts.size();k++){int m=opts[k];
        if((m&ok)!=m||(m&must)!=must)continue;
        rows[i]=m;
        unsigned y=m;while(y){int j=__builtin_ctz(y);y&=y-1;deg[j]++;}
        dfs(i+1,k+1);
        y=m;while(y){int j=__builtin_ctz(y);y&=y-1;deg[j]--;}
    }
}
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    N=atoi(argv[1]);
    if(N<4||N>12)return 2;
    for(int u=0;u<(1<<N);u++)if(__builtin_popcount((unsigned)u)==3)opts.push_back(u);
    rows[0]=7;deg[0]=deg[1]=deg[2]=1;dfs(1,1);
    for(int k=0;k<2;k++)for(int t=0;t<2;t++){
        printf("hist %d %d %d",N,k,t);for(int j=0;j<=N;j++)printf(" %lld",table[k][t][j]);puts("");
    }
}
