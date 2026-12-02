// Independent implementation: generate symmetry classes with a generator graph,
// accumulate the two posterior decision costs directly, and enumerate subsets
// by removing their lowest set bit instead of using Gray-code correlations.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <queue>
#include <set>
#include <stdexcept>
#include <vector>

using I=std::int64_t;
constexpr int cap=16;
using Feature=std::array<I,16>;  // two first messages x at most eight target bits

std::vector<int> first_encoders(int n){
    const int states=1<<n, full=(1<<states)-1;
    std::vector<std::array<int,cap>> transforms;
    for(int j=0;j<n;++j){
        std::array<int,cap> flip{};
        for(int x=0;x<states;++x) flip[x]=x^(1<<j);
        transforms.push_back(flip);
    }
    for(int j=1;j<n;++j){
        std::array<int,cap> swap{};
        for(int x=0;x<states;++x){
            int t=((x>>j)^(x>>(j-1)))&1;
            swap[x]=x^(t<<j)^(t<<(j-1));
        }
        transforms.push_back(swap);
    }
    std::vector<bool> reached(1<<states);
    std::vector<int> leaders;
    for(int f=0;f<=full;f+=2) if(!reached[f]){
        leaders.push_back(f);
        std::queue<int> pending;
        pending.push(f);reached[f]=true;
        while(!pending.empty()){
            int k=pending.front();pending.pop();
            for(auto &move:transforms){
                int z=0;
                for(int x=0;x<states;++x) if((k>>x)&1) z|=1<<move[x];
                if(z&1) z^=full;
                if(!reached[z]) {reached[z]=true;pending.push(z);}
            }
        }
    }
    return leaders;
}

std::array<I,3> direct(int n,const std::vector<int>& leaders,const std::vector<I>& w){
    const int states=1<<n, parts=1<<(states-1), width=4*n;
    std::vector<Feature> sums(parts);
    I highest=-1, mass=0;
    for(int x=0;x<states;++x) for(int y=0;y<states;++y) mass+=w[std::popcount(unsigned(x^y))];
    if(mass<=0 || mass>1000000000000000LL) throw std::runtime_error("weight range");
    for(int f:leaders) {
        std::array<Feature,cap> by_y{};
        Feature total{};
        for(int x=0;x<states;++x) for(int y=0;y<states;++y) {
            int first=(f>>x)&1;
            for(int j=0;j<2*n;++j){
                int bit=j<n ? (x>>j)&1 : (y>>(j-n))&1;
                int k=first*2*n+j;
                I d=(2*bit-1)*w[std::popcount(unsigned(x^y))];
                by_y[y][k]+=d;
                total[k]+=d;
            }
        }
        for(int m=0;m<parts;++m){
            const int lower=m & (m-1);
            int y=m ? 1+std::countr_zero(unsigned(m)) : 0;
            I score=0;
            for(int k=0;k<width;++k){
                I t=m ? sums[lower][k]+by_y[y][k] : 0;
                sums[m][k]=t;
                score+=std::abs(t)+std::abs(total[k]-t);
            }
            highest=std::max(highest,score);
        }
    }
    return {2*n*mass-highest,4*n*mass,I(leaders.size())};
}

int main(int argc,char **argv){
    if(argc!=2) return 2;
    int n=std::atoi(argv[1]);
    if(n<2 || n>4) return 2;
    auto reps=first_encoders(n);
    std::vector<I>w(n+1);
    while(std::cin>>w[0]){
        for(int h=1;h<=n;++h) if(!(std::cin>>w[h]))return 2;
        if(*std::min_element(w.begin(),w.end())<0) return 2;
        auto value=direct(n,reps,w);
        std::cout<<value[0]<<" "<<value[1]<<" "<<value[2]<<"\n"<<std::flush;
    }
}
