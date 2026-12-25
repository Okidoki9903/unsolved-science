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
int red(int x){x%=19;return x<0?x+19:x;}
M quotient(M g){
 // H consists of I+19*[u,v;0,-u]. Use the first nonzero mod-19
 // entry to choose sign, then kill the two high digits in the top row.
 for(int x:g)if(int a=red(x);a){if(a>19-a)for(int &z:g)z=z?361-z:0;break;}
 auto [a,b,c,d]=g;
 int u=red(-(a/19)*red(d)+(b/19)*red(c));
 return {red(a),red(b),(c+361-19*u*red(c)%361)%361,(d+361-19*u*red(d)%361)%361};
}
U place(int t,M a){return (U(a[0])<<32)|(U(a[1])<<23)|(U(a[2])<<14)|(U(a[3])<<5)|t;}
U mult(U p, const Edge&e){
 int a=p>>32,b=(p>>23)&511,c=(p>>14)&511,d=(p>>5)&511;
 auto [x,y,z,w]=e.second;
 M r{(a*x+b*z)%361,(a*y+b*w)%361,(c*x+d*z)%361,(c*y+d*w)%361};
 return place(e.first,quotient(r));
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
using I=uint32_t;
struct Q { U key; std::array<I, 8> edges{}; unsigned len=0, ready=0, denied=0, mark=0; };
struct Row { U key; std::array<I,6> edges{}; unsigned ready=0; int active=-1; };
std::vector<Q> Qs;
std::vector<Row> Rs;
std::unordered_map<U,I> qindex,rindex;
I qi(U q){
 auto [it,ins]=qindex.try_emplace(q,Qs.size());
 if(ins)Qs.push_back(Q{q});
 return it->second;
}
I ri(U r){
 auto [it,ins]=rindex.try_emplace(r,Rs.size());
 if(ins)Rs.push_back(Row{r});
 return it->second;
}
std::array<I,6> rq(I r){
 if(!Rs[r].ready){
  U k=Rs[r].key;int j=0;
  for(auto&e:R[k&31])Rs[r].edges[j++]=qi(mult(k,e));
  Rs[r].ready=1;
 }
 return Rs[r].edges;
}
std::vector<I> rodd, dchosen;
V chosen;
int rootType;
unsigned epoch=0;
void flip(I q){
 if(!Qs[q].ready){
  U k=Qs[q].key;int n=0;
  for(auto&e:C[k&31])Qs[q].edges[n++]=ri(mult(k,e));
  Qs[q].len=n;Qs[q].ready=1;
 }
 for(unsigned j=0;j<Qs[q].len;++j){
  I i=Qs[q].edges[j];
  int at=Rs[i].active;
  if(at<0){Rs[i].active=rodd.size();rodd.push_back(i);}
  else {I end=rodd.back();rodd[at]=end;Rs[end].active=at;rodd.pop_back();Rs[i].active=-1;}
 }
}
U nodes=0,proofnodes=0,cyc=0,one=0,more=0,maxwt=0;
std::unordered_map<U,int> chosenWeight;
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
 chosen.clear();for(I q:dchosen)chosen.push_back(Qs[q].key);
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
   if(std::getenv("CSS_CERTS")){std::cout<<"CERT";for(U q:chosen)std::cout<<" "<<q;std::cout<<" /";for(U r:proofpath)std::cout<<" "<<r;std::cout<<"\n";}
   return false;
  }
 }
 std::cout<<"UNCLASSIFIED";for(U q:chosen)std::cout<<" "<<q;std::cout<<"\n";return true;
}
int maxdeg=0;
bool search(int k){
 ++nodes;
 if(rodd.empty())return classify();
 if(int(rodd.size())>k*maxdeg)return false;
 if(++epoch==0){for(auto &q:Qs)q.mark=0;++epoch;}
 int cover=0,bestN=7;
 std::array<I,6> best,avail;
 for(std::size_t t=rodd.size();t>0;--t){
  I r=rodd[t-1];
  bool separate=true;int nn=0;
  for(I q:rq(r)){
   auto &p=Qs[q];if(p.denied||int(p.key&31)>rootType)continue;
   avail[nn++]=q;
   if(p.mark==epoch)separate=false;
  }
  if(nn==0)return false;
  if(separate){
   if(++cover>k)return false;
   for(int j=0;j<nn;++j)Qs[avail[j]].mark=epoch;
  }
  if(nn<bestN){bestN=nn;best=avail;}
 }
 for(int j=0;j<bestN;++j)Qs[best[j]].denied=1;
 for(unsigned mask=1;mask<(1u<<bestN);++mask){
  int w=std::popcount(mask);
  if(w%2==0||w>k)continue;
  for(int j=0;j<bestN;++j)if((mask>>j)&1u){dchosen.push_back(best[j]);flip(best[j]);}
  if(search(k-w))return true;
  for(int j=0;j<bestN;++j)if((mask>>j)&1u)flip(best[j]);
  dchosen.resize(dchosen.size()-w);
 }
 for(int j=0;j<bestN;++j)Qs[best[j]].denied=0;
 return false;
}
int main(int argc,char** argv){
 if(argc!=7)return 2;
 int orbit=std::atoi(argv[6]);assert(orbit>=0&&orbit<=19);
 sec=std::atoi(argv[1]);cap=std::atoi(argv[2]);first=std::atoi(argv[3]);last=std::atoi(argv[4]);proofmax=std::atoi(argv[5]);
 std::cin>>mod;assert(mod==361&&cap<32&&sec>=0&&sec<2);
 for(int t=0;t<16;++t)for(int j=0;j<6;++j){
  int q;M a;std::cin>>q>>a[0]>>a[1]>>a[2]>>a[3];assert(q>=0&&q<19);
  R[t].push_back({q,a});(t/8==sec?C:F)[q].push_back({t,inverse(a)});
 }
 for(auto& c:C)maxdeg=std::max<int>(maxdeg,c.size());
 assert(maxdeg<16);
 // Pre-block all qubits with types below the normalized root type.
 // Those types are never present in a support whose least type is root.
 for(int root=first;root<=last;++root) {
  rootType=root; I q=qi(place(root,quotient(orbit==19?M{0,360,1,0}:M{1,0,orbit,1})));Qs[q].denied=1;dchosen={q};flip(q);nodes=proofnodes=cyc=one=more=maxwt=0;
  bool hit=search(cap-1);
  std::cout<<"root "<<root<<" nodes "<<nodes<<" syndromeless "<<cyc<<" one "<<one<<" more "<<more<<" max_product "<<maxwt<<" proof_nodes "<<proofnodes<<" status "<<(hit?"UNCLASSIFIED":"EXHAUSTED")<<std::endl;
  if(hit)return 3;
  flip(q);Qs[q].denied=0;assert(rodd.empty());
 }
}
