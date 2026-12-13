/* Enumerate connected block incidence matrices. Rank units are N/2. */
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
struct Run {
 int e,m,n,t,u,cap;
 array<int,12> d{},f{},rem{};
 array<array<int,12>,12> M{};
 array<int,12> key{};
 uint64_t made=0,first=0,second=0;
 bool connected() {
   int l=1,r=0,lastl=0,lastr=0;
   while(l!=lastl||r!=lastr){
     lastl=l;lastr=r;
     for(int i=0;i<m;++i)for(int j=0;j<n;++j)if(M[i][j]){
       if(l>>i&1)r|=1<<j;
       if(r>>j&1)l|=1<<i;
     }
   }
   return l==(1<<m)-1&&r==(1<<n)-1;
 }
 int forest(bool tr) {
   int a=tr?n:m,b=tr?m:n; int p[12];
   for(int j=0;j<b;++j)p[j]=j;
   auto get=[&](int i){while(p[i]!=i)i=p[i];return i;};
   int r=0;
   for(int i=0;i<a;++i)if((tr?f:d)[i]==2){
     int x=-1,y=-1;
     for(int j=0;j<b;++j)if(tr?M[j][i]:M[i][j]){
       if(x<0)x=j;else y=j;
     }
     if(y>=0){int u=get(x),v=get(y);if(u!=v){p[u]=v;++r;}}
   }
   return r;
 }
 bool cert(bool doubles){
   int R=(1<<m)-1,C=(1<<n)-1,a[12]={},single[12]={},tw[12]={};
   for(int i=0;i<m;++i)for(int j=0;j<n;++j)if(M[i][j]){
     a[i]|=1<<j;
     if(M[i][j]==1)single[i]|=1<<j;
     if(M[i][j]==2&&(d[i]==2||f[j]==2))tw[i]|=1<<j;
   }
   auto search=[&](auto &&self,int rows,int cols,int needed)->bool{
     if(needed<=0)return true;
     if(2*min(popcount(unsigned(rows)),popcount(unsigned(cols)))<needed)return false;
     for(int rem=rows;rem;rem&=rem-1){
       int i=countr_zero(unsigned(rem));
       // Keep one supported pivot column for this row. All other
       // neighbors are out of the selected later-column set.
       int pick=(single[i]|(doubles?tw[i]:0))&cols;
       if(!pick)continue;
       for(int x=pick;x;x&=x-1){
         int j=countr_zero(unsigned(x));
         int step=(single[i]>>j&1)?2:1;
         if(self(self,rows^(1<<i),cols&~a[i],needed-step))return true;
       }
     }
     return false;
   };
   return search(search,R,C,cap/30+1);
 }
 void count() {
   if(!connected())return;
   ++made;
   if(20*max(t,u)>cap || 60*max(forest(false),forest(true))>cap || cert(false))return;
   ++first;
   if(cert(true))return;
   ++second;
   cout<<"survivor "<<e<<" "<<m<<" "<<n<<" ";
   for(int i=0;i<m;++i){for(int j=0;j<n;++j)cout<<M[i][j];if(i+1<m)cout<<"/";}
   cout<<"\n";
 }
 void row(int i){
   if(i==m){count();return;}
   auto fill=[&](auto&&self,int j,int left,int code)->void{
     if(j==n){
       if(left || (i>0&&d[i-1]==d[i]&&code<key[i-1]))return;
       key[i]=code;
       row(i+1);
       return;
     }
     for(int v=0;v<=min(left,rem[j]);++v){
       // Last row must use the complete outstanding column deficit.
       if(i+1==m && v!=rem[j])continue;
       M[i][j]=v;rem[j]-=v;
       if(rem[j]<=3*(m-i-1))self(self,j+1,left-v,code*4+v);
       rem[j]+=v;
     }
   };
   fill(fill,0,d[i],0);
 }
};
int main(int argc,char**argv){
 int maxe=argc>1?atoi(argv[1]):19;
 if(maxe<1||maxe>20)return 2;
 uint64_t all=0,first=0,last=0;
 for(int e=2;e<=maxe;++e){
   uint64_t E=0,F=0,G=0;
   for(int m=(e+2)/3;m<=e/2;++m)for(int n=m;n<=e/2;++n){
     int t=e-2*m,u=e-2*n;
     if(t<0||u<0||t>m||u>n||(t==m&&u==n)||10*(t+u)<3*e)continue;
     Run r; r.e=e;r.m=m;r.n=n;r.t=t;r.u=u;r.cap=20*(m+2*n)-18*e;
     for(int i=0;i<m;++i)r.d[i]=2+(i>=m-t);
     for(int j=0;j<n;++j)r.rem[j]=r.f[j]=2+(j>=n-u);
     r.row(0); E+=r.made;F+=r.first;G+=r.second;
   }
   cout<<"count "<<e<<" "<<E<<" "<<F<<" "<<G<<"\n"<<flush;
   all+=E;first+=F;last+=G;
 }
 cout<<"total "<<all<<" "<<first<<" "<<last<<"\n";
}
