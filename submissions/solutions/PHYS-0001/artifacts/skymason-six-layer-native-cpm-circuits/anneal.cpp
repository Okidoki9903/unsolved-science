#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
struct Cl {bool data;vector<pair<int,int>> e;};
int main(int argc,char **argv){
 int L=atoi(argv[1]),seed=atoi(argv[2]),R=atoi(argv[3]);
 int nr,nc,np;cin>>nr>>nc>>np;
 vector<array<int,6>> rows(nr);
 for(auto &a:rows)for(auto &i:a)cin>>i;
 vector<Cl> cs;
 vector<vector<int>> adj(nr*6);
 auto make=[&](bool data,int l){
  vector<pair<int,int>> x(l);
  for(auto &p:x){cin>>p.first>>p.second;adj[p.first].push_back(cs.size());adj[p.second].push_back(cs.size());}
  cs.push_back({data,x});
 };
 for(int j=0;j<nc;j++)make(true,1);
 for(int j=0;j<np;j++){int l;cin>>l;make(false,l);}
 for(auto &a:adj){sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());}
 mt19937 r(seed);uniform_real_distribution<double> u(0,1);vector<int> g(nr*6);
 auto val=[&](int j){auto &z=cs[j];int b=0;for(auto [x,y]:z.e){if(z.data)b^=g[x]==g[y];else b^=g[x]<g[y];}return b;};
 vector<int> old(cs.size());
 vector<double> probability(100000);
 int best=100000;
 for(int it=0;it<R;it++){
  for(auto a:rows){vector<int> s(L);for(int j=0;j<L;j++)s[j]=j;shuffle(s.begin(),s.end(),r);for(int j=0;j<6;j++)g[a[j]]=s[j];}
  int energy=0;for(int i=0;i<(int)cs.size();i++)energy+=old[i]=val(i);
  for(int i=0;i<32000;i++){
   if(energy<best){
    best=energy;
    if(!best){for(auto p:g)cout<<p<<' ';cout<<'\n';return 0;}
   }
   auto row=rows[r()%nr];int a=row[r()%6],b=-1,ng=r()%L;
   if(ng==g[a])continue;
   for(int j:row)if(g[j]==ng)b=j;
   int ga=g[a];g[a]=ng;if(b>=0)g[b]=ga;
   vector<int> delta=adj[a];if(b>=0)for(int p:adj[b])if(!binary_search(adj[a].begin(),adj[a].end(),p))delta.push_back(p);
   int diff=0;for(int j:delta)diff+=val(j)-old[j];
   double t=1.4-1.36*i/32000.;
   if(diff<=0||u(r)<exp(-diff/t)){energy+=diff;for(int j:delta)old[j]=val(j);}
   else {g[a]=ga;if(b>=0)g[b]=ng;}
  }
 }
 cerr<<"best "<<best<<'\n';return 1;
}
