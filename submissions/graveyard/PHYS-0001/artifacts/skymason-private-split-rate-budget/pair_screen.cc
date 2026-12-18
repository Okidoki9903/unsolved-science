#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <vector>

constexpr int W=8; // 512 syndrome bits
using V=std::array<uint64_t,W>;
using C=std::vector<V>;
uint32_t tag(int i) {
 uint64_t x=uint64_t(i)+0x9e3779b97f4a7c15ULL;
 x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;
 return uint32_t(x^(x>>31));
}
bool bit(const V &v,int i) {return (v[i/64]>>(i%64))&1;}
void add(V &u,const V &v) {for(int j=0;j<W;++j)u[j]^=v[j];}
int high(const V &u) {
 for(int j=W-1;j>=0;--j)if(u[j])return j*64+63-std::countl_zero(u[j]);
 return -1;
}
uint32_t fp(const V &u) {
 uint32_t h=0;
 for(int i=0;i<W;++i){uint64_t a=u[i];while(a){h^=tag(64*i+std::countr_zero(a));a&=a-1;}}
 return h;
}
struct Lookup {
 std::vector<uint64_t> table;
 unsigned shift;
 explicit Lookup(int n){
  size_t need=4ULL*(size_t(n)*(n-1)/2+n+1);
  auto z=std::bit_ceil(need);table.resize(z);
  shift=32-std::countr_zero(z);
 }
 void clear(){std::fill(table.begin(),table.end(),0);}
 bool put(uint32_t k,int i,int j,const C&v) {
  const uint32_t code=(uint32_t(i)<<16)|uint32_t(j);
  assert(code);
  // fibonacci hashing of the exact-match accelerator key
  size_t p=uint32_t(k*0x9e3779b1u)>>shift;
  size_t mask=table.size()-1;
  for(;table[p];p=(p+1)&mask){
   auto entry=table[p];if(uint32_t(entry>>32)!=k)continue;
   auto old=uint32_t(entry);
   auto a=old>>16,b=old&65535;
   bool same=true;
   for(int w=0;w<W;++w){
    if((v[i][w]^v[j][w])!=(v[a][w]^v[b][w])){same=false;break;}
   }
   if(same)return true;
  }
  table[p]=(uint64_t(k)<<32)|code;return false;
 }
};
struct Counters {uint64_t pairs{},subsets{},inside{},collision{};};
int permissive(const C &cols,const std::vector<int>& points,Lookup &lookup,Counters& c) {
 ++c.pairs;
 const int n=cols.size();
 std::array<V,512> basis{};
 std::vector<int> piv;
 std::vector<bool> inside(n);
 for(int p:points) {
  V u=cols[p];inside[p]=true;
  for(int i=high(u);i>=0;i=high(u)){
   if(high(basis[i])<0){basis[i]=u;piv.push_back(i);break;}
   add(u,basis[i]);
  }
 }
 auto nullity=points.size()-piv.size();
 if(nullity<2)throw std::runtime_error("pair does not lie in supplied kernel");
 if(nullity>2){++c.inside;return 1;}
 std::sort(piv.rbegin(),piv.rend());
 C projected;
 projected.reserve(n+2);
 // record 0-subset using two distinct synthetic zero columns; column 0
 // on its own is the sentinel for singleton encoding.
 projected.push_back({});projected.push_back({});
 std::vector<uint32_t> tags{0,0};
 for(int j=0;j<n;++j)if(!inside[j]){
  V v=cols[j];for(int k:piv)if(bit(v,k))add(v,basis[k]);
  tags.push_back(fp(v));projected.push_back(v);
 }
 lookup.clear();
 ++c.subsets;
 if(lookup.put(0,0,1,projected))throw std::runtime_error("uncleared table");
 for(int i=2;i<int(projected.size());++i) {
  ++c.subsets;
  if(lookup.put(tags[i],0,i,projected)){++c.collision;return 2;}
  for(int j=2;j<i;++j){
   ++c.subsets;
   if(lookup.put(tags[i]^tags[j],j,i,projected)){++c.collision;return 2;}
  }
 }
 return 0;
}
C readcols(int n,int rows){
 if(rows<1||rows>64*W)throw std::runtime_error("bad syndrome width");
 C out(n);
 for(int i=0;i<rows;++i){
  int k;if(!(std::cin>>k)||k<0||k>n)throw std::runtime_error("bad row");
  for(int u=0;u<k;++u){
   int j;if(!(std::cin>>j)||j<0||j>=n)throw std::runtime_error("bad coordinate");
   out[j][i/64]^=uint64_t(1)<<(i%64);
  }
 }
 return out;
}
int main(){
 int n,r,rr,ee;
 if(!(std::cin>>n>>r>>rr>>ee)||n<2||n>1024)return 1;
 std::vector<std::vector<int>> checks(r);
 for(auto &v:checks){
  int k;if(!(std::cin>>k)||k<1||k>n)return 2;
  v.resize(k);
  for(auto &j:v)if(!(std::cin>>j)||j<0||j>=n)return 2;
  if(!std::is_sorted(v.begin(),v.end()))return 2;
 }
 const C quick=readcols(n,rr),exact=readcols(n,ee);
 Lookup table(n);Counters fast,full;
 for(int i=0;i<r;++i){
  for(int j=i+1;j<r;++j){
   std::vector<int> u;
   std::set_union(checks[i].begin(),checks[i].end(),checks[j].begin(),checks[j].end(),std::back_inserter(u));
   if(permissive(quick,u,table,fast) && permissive(exact,u,table,full))
    std::cout<<"edge "<<i<<' '<<j<<'\n';
  }
 }
 auto line=[](const char* s,Counters d){std::cout<<s<<' '<<d.pairs<<' '<<d.subsets<<' '<<d.inside<<' '<<d.collision<<'\n';};
 line("relaxed",fast);line("exact",full);
}
