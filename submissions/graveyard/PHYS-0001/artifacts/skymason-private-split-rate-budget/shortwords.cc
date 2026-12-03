#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
template<unsigned W> struct Search {
 using Word=std::array<uint64_t,W>;
 std::vector<Word> rows,hits;
 uint64_t checked=0;
 unsigned max_support,max_weight;
 void visit(unsigned start,unsigned d,const Word& v) {
  ++checked;
  unsigned w=0;for(auto x:v)w+=std::popcount(x);
  if(w&&w<=max_weight)hits.push_back(v);
  if(d==max_support)return;
  for(unsigned j=start;j<rows.size();++j){
   Word x;for(unsigned i=0;i<W;++i)x[i]=v[i]^rows[j][i];visit(j+1,d+1,x);
  }
 }
 void run(unsigned n,unsigned c,unsigned w) {
  max_support=c;max_weight=w;rows.resize(n);
  for(auto& x:rows)for(auto& y:x)if(!(std::cin>>y))throw std::runtime_error("bad input");
  visit(0,0,{});
  std::cout<<checked<<' '<<hits.size()<<'\n';
  for(const auto& x:hits){for(auto y:x)std::cout<<y<<' ';std::cout<<'\n';}
 }
};
int main(){
 unsigned n,w,k,d;if(!(std::cin>>n>>w>>k>>d)||d>10||k>5)return 1;
 switch(w){
 case 1:Search<1>().run(n,k,d);break;case 2:Search<2>().run(n,k,d);break;
 case 3:Search<3>().run(n,k,d);break;case 4:Search<4>().run(n,k,d);break;
 case 5:Search<5>().run(n,k,d);break;case 6:Search<6>().run(n,k,d);break;
 case 7:Search<7>().run(n,k,d);break;case 8:Search<8>().run(n,k,d);break;
 case 9:Search<9>().run(n,k,d);break;case 10:Search<10>().run(n,k,d);break;
 default:return 2;
 }
}
