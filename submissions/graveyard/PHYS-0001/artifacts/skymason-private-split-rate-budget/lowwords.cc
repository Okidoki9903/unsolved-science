#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using Word=std::array<uint64_t,16>;
Word rows[1024];
int r,w,cap;
uint64_t visited[7]{}, hits[7][7]{};
void walk(int a, int m,Word v) {
    ++visited[m]; int t=0;
    for(int i=0;i<w;++i)t+=std::popcount(v[i]);
    if(t>0 && t<=6) ++hits[m][t];
    if(m==cap) return;
    for(int j=a;j<r;++j){
        Word u=v;
        for(int i=0;i<w;++i)u[i]^=rows[j][i];
        walk(j+1,m+1,u);
    }
}
int main() {
    if(!(std::cin>>r>>w>>cap) || r>1024 || w>16 || cap<0 || cap>6 || r<1 || w<1) return 1;
    for(int i=0;i<r;++i)for(int j=0;j<w;++j)if(!(std::cin>>rows[i][j]))return 2;
    walk(0,0,{});
    for(int i=0;i<=6;++i){
        std::cout<<visited[i];
        for(int j=1;j<=6;++j)std::cout<<' '<<hits[i][j];
        std::cout<<'\n';
    }
}
