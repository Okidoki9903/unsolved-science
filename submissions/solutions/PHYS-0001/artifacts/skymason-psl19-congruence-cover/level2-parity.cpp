// Search normalized short supports in a CSS right-voltage cover.
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using U=uint64_t;
using V=std::vector<U>;
using M=std::array<int,4>;
using Edge=std::pair<int,M>;
int mod, sec, cap, first, last, proofmax;
M norm(M a) {
 for(int &v:a){v%=mod;if(v<0)v+=mod;}
 for(int v:a)if(v){ if(v>mod-v) for(int &w:a)if(w)w=mod-w; break; }
 return a;
}
M inverse(M a){return norm({a[3],-a[1],-a[2],a[0]});}
using Fast=std::array<std::array<int,512>,4>;
U place(int t,M a){return (U(a[0])<<32)|(U(a[1])<<23)|(U(a[2])<<14)|(U(a[3])<<5)|t;}
U mult(U p, const Edge&e){
 int a=p>>32,b=(p>>23)&511,c=(p>>14)&511,d=(p>>5)&511;
 auto [x,y,z,w]=e.second;
 return place(e.first,norm({a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w}));
}
std::array<std::vector<Edge>,16> R;
std::array<std::vector<Edge>,19> C,F;
std::unordered_map<U,std::array<U,6>> rowmemo;
std::unordered_map<U,V> colmemo;
std::array<U,6> row(U p){
 auto it=rowmemo.find(p);if(it!=rowmemo.end())return it->second;
 std::array<U,6> z; int j=0;for(auto&e:R[p&31])z[j++]=mult(p,e);
 if(rowmemo.size()<500000)rowmemo.emplace(p,z);
 return z;
}
V col(U p){
 auto it=colmemo.find(p);if(it!=colmemo.end())return it->second;
 V z;for(auto&e:C[p&31])z.push_back(mult(p,e));
 if(colmemo.size()<500000)colmemo.emplace(p,z);
 return z;
}
void toggle(V& v,U q){ auto p=std::find(v.begin(),v.end(),q);if(p!=v.end()){*p=v.back();v.pop_back();}else v.push_back(q); }
V odd,blocked,chosen; int rootType;
U nodes=0,proofnodes=0,cyc=0,one=0,more=0,maxwt=0;
std::unordered_map<U,int> chosenWeight;
bool known(U q){ return int(q&31)>rootType || std::find(blocked.begin(),blocked.end(),q)!=blocked.end(); }
V proofpath, residual;
bool prove(int limit) {
 ++proofnodes;
 if(residual.empty())return true;
 if(limit==0||int(residual.size())>6*limit)return false;
 // A certificate can be produced by any collection of opposite check rows.
 // Select the unresolved qubit incident to the fewest candidate rows.
 U q=*std::min_element(residual.begin(),residual.end(),[](U a,U b){return F[a&31].size()<F[b&31].size();});
 std::array<std::pair<int,U>,16> opts{};int n=0;
 for(auto &e:F[q&31]){
  U r=mult(q,e);
  if(std::find(proofpath.begin(),proofpath.end(),r)!=proofpath.end())continue;
  int score=0;for(U z:row(r))score+=std::find(residual.begin(),residual.end(),z)!=residual.end();
  opts[n++]={-score,r};
 }
 std::sort(opts.begin(),opts.begin()+n);
 for(int i=0;i<n;++i){
  const U r=opts[i].second; auto rr=row(r);
  for(U z:rr)toggle(residual,z);
  proofpath.push_back(r);
  if(prove(limit-1))return true;
  proofpath.pop_back();
  for(U z:rr)toggle(residual,z);
 }
 return false;
}
bool classify(){
 ++cyc;
 for(int i=1;i<=proofmax;++i){
  proofpath.clear(); residual=chosen;
  if(prove(i)){
   maxwt=std::max<U>(maxwt,proofpath.size());
   if(proofpath.size()==1)++one;else ++more;
   V independent;
   for(U p:proofpath)for(auto&e:R[p&31])toggle(independent,mult(p,e));
   std::sort(independent.begin(),independent.end());
   auto c=chosen;std::sort(c.begin(),c.end());
   if(independent!=c){std::cerr<<"INVALID CERTIFICATE\n";std::exit(7);}
   std::cout<<"CERT";for(U q:chosen)std::cout<<" "<<q;std::cout<<" /";for(U r:proofpath)std::cout<<" "<<r;std::cout<<"\n";
   return false;
  }
 }
 std::cout<<"UNCLASSIFIED";for(U q:chosen)std::cout<<" "<<q;std::cout<<"\n";return true;
}
int maxdeg=0;
bool search(int k){
 ++nodes;
 if(odd.empty())return classify();
 if(int(odd.size())>k*maxdeg)return false;
 int cover=0,bestN=7;
 std::array<U,6> best;
 std::array<U,192> tagged;int ntag=0;
 for(std::size_t ix=odd.size();ix>0;--ix){
  U check=odd[ix-1];
  auto rr=row(check);
  bool separate=true;int nn=0;std::array<U,6> avail;
  for(U q:rr){
   if(known(q))continue;
   avail[nn++]=q;
   if(separate&&std::find(tagged.begin(),tagged.begin()+ntag,q)!=tagged.begin()+ntag)separate=false;
  }
  if(nn==0)return false;
  if(separate){
   if(++cover>k)return false;
   for(int j=0;j<nn;++j)tagged[ntag++]=avail[j];
  }
  if(nn<bestN){bestN=nn;best=avail;}
 }
 const auto n=blocked.size();
 for(int j=0;j<bestN;++j)blocked.push_back(best[j]);
 for(unsigned mask=1;mask<(1u<<bestN);++mask){
  int nbit=std::popcount(mask);
  if(nbit%2==0||nbit>k)continue;
  for(int j=0;j<bestN;++j)if((mask>>j)&1u) {
   chosen.push_back(best[j]);for(U r:col(best[j]))toggle(odd,r);
  }
  if(search(k-nbit))return true;
  for(int j=0;j<bestN;++j)if((mask>>j)&1u)for(U r:col(best[j]))toggle(odd,r);
  chosen.resize(chosen.size()-nbit);
 }
 blocked.resize(n);return false;
}
int main(int argc,char** argv){
 if(argc!=6)return 2;
 sec=std::atoi(argv[1]);cap=std::atoi(argv[2]);first=std::atoi(argv[3]);last=std::atoi(argv[4]);proofmax=std::atoi(argv[5]);
 std::cin>>mod;assert(mod>1&&mod<512&&cap<32&&sec>=0&&sec<2);
 for(int t=0;t<16;++t)for(int j=0;j<6;++j){
  int q;M a;std::cin>>q>>a[0]>>a[1]>>a[2]>>a[3];assert(q>=0&&q<19);
  R[t].push_back({q,a});(t/8==sec?C:F)[q].push_back({t,inverse(a)});
 }
 for(auto& c:C)maxdeg=std::max<int>(maxdeg,c.size());
 assert(maxdeg<16);
 // Pre-block all qubits with types above the normalized root type.
 // Those types are never present in a support whose greatest type is root.
 for(int root=first;root<=last;++root) {
  rootType=root; U q=place(root,{1,0,0,1});blocked={q};chosen={q};odd=col(q);nodes=proofnodes=cyc=one=more=maxwt=0;
  bool hit=search(cap-1);
  std::cout<<"root "<<root<<" nodes "<<nodes<<" syndromeless "<<cyc<<" one "<<one<<" more "<<more<<" max_product "<<maxwt<<" proof_nodes "<<proofnodes<<" status "<<(hit?"UNCLASSIFIED":"EXHAUSTED")<<std::endl;
  if(hit)return 3;
 }
}
