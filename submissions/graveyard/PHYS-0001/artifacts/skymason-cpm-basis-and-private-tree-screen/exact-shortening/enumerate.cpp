#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using Bits=__uint128_t;
Bits col[196];std::vector<int> adj[84];std::vector<int> path;
std::array<bool,196> ban{};
std::vector<Bits> piv;
int limit;
uint64_t visited;
unsigned pop(Bits x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
Bits red(Bits x) {
  for(auto p:piv){Bits s=p&(-p);if(x&s)x^=p;}
  return x;
}
void dfs(Bits syndrome){
  ++visited;
  if(!syndrome) {
    auto p=path;
    std::sort(p.begin(),p.end());
    std::cout<<'w';for(auto j:p)std::cout<<' '<<j;
    std::cout<<'\n';return;
  }
  int rem=limit-(int)path.size();
  if(!rem||pop(syndrome)>3u*rem)return;
  std::vector<int> cand;
  for(int i=0;i<84;i++)if((syndrome>>i)&1){
    std::vector<int> temp;
    for(int j:adj[i])if(!ban[j]&&red(col[j]))temp.push_back(j);
    if(temp.empty())return;
    if(cand.empty()||temp.size()<cand.size())cand.swap(temp);
  }
  for(int j:cand){
    auto p=red(col[j]);
    ban[j]=true;path.push_back(j);piv.push_back(p);
    dfs(syndrome^col[j]);
    piv.pop_back();path.pop_back();
  }
  for(int j:cand)ban[j]=false;
}
int main(){
  std::ios::sync_with_stdio(false);
  std::cin>>limit;
  for(int i=0;i<84;i++)for(int k=0;k<6;k++){
    int j;std::cin>>j;adj[i].push_back(j);col[j]|=Bits(1)<<i;
  }
  for(int i=0;i<84;i+=14){
    visited=0;
    std::cout<<"r "<<i<<'\n';
    dfs(Bits(1)<<i);
    std::cout<<"c "<<visited<<'\n';
  }
}
