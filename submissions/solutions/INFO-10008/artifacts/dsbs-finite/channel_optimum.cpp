// Minimize Hamming distortion for two one-bit encoders, with a finite binary source.
// The input gives nonnegative integer joint weights per source pair at each Hamming distance.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Int = std::int64_t;
constexpr int MaxN=4;
constexpr int MaxStates=1<<MaxN;
using Vector=std::array<Int,2*MaxN>;
using Map=std::array<int,MaxStates>;

std::vector<int> canonical_first(int n) {
    const int states=1<<n, tables=1<<states;
    std::vector<int> perm(n);
    std::iota(perm.begin(),perm.end(),0);
    std::vector<Map> actions;
    do {
        for (int flip=0;flip<states;++flip) {
            Map a{};
            for (int x=0;x<states;++x) {
                int permuted=0;
                for(int j=0;j<n;++j) permuted|=((x>>j)&1)<<perm[j];
                a[x]=permuted^flip;
            }
            actions.push_back(a);
        }
    } while(std::next_permutation(perm.begin(),perm.end()));
    std::vector<bool> seen(tables,false);
    std::vector<int> reps;
    for (int f=0;f<tables;f+=2) if (!seen[f]) {
        reps.push_back(f);
        for(const auto &a:actions) {
            int image=0;
            for(int x=0;x<states;++x) image|=((f>>x)&1)<<a[x];
            if (image&1) image^=tables-1;
            seen[image]=true;
        }
    }
    return reps;
}

struct Answer { Int numerator,denominator; int first,second; };
Answer optimum(int n,const std::vector<int>& reps,const std::vector<Int>& shell) {
    const int states=1<<n, normalized=1<<(states-1);
    std::array<std::array<Int,MaxStates>,MaxStates> weight{};
    Int mass=0;
    for(int x=0;x<states;++x) for(int y=0;y<states;++y){
        weight[x][y]=shell[std::popcount(unsigned(x^y))];
        mass+=weight[x][y];
    }
    if (mass==0 || mass>1000000000000000LL) throw std::runtime_error("weight range");
    // Sums for target signs multiplied by the sign of the second message.
    std::array<Vector,MaxStates> by_y{};
    for (int x=0;x<states;++x) for(int y=0;y<states;++y) for (int j=0;j<2*n;++j) {
        const int truth=j<n ? (x>>j)&1 : (y>>(j-n))&1;
        by_y[y][j]+=(2*truth-1)*weight[x][y];
    }
    std::vector<Vector> abs_b(normalized);
    Vector b{};
    for(int y=0;y<states;++y) for(int j=0;j<2*n;++j) b[j]-=by_y[y][j];
    std::vector<int> flipped(normalized),step(normalized);
    for(int g=0;g<normalized;++g) {
        if(g) {
            flipped[g]=1+std::countr_zero(unsigned(g));
            step[g]=(((((g^(g>>1))<<1)>>flipped[g])&1) ? 2:-2);
            for(int j=0;j<2*n;++j) b[j]+=step[g]*by_y[flipped[g]][j];
        }
        for(int j=0;j<2*n;++j) abs_b[g][j]=std::abs(b[j]);
    }
    Int best=-1;
    int best_f=0,best_g=0;
    for(int f:reps) {
        std::array<Vector,MaxStates> by_fy{};
        Vector a{},c{};
        for(int x=0;x<states;++x) for(int y=0;y<states;++y) for(int j=0;j<2*n;++j) {
            const int truth=j<n ? (x>>j)&1 : (y>>(j-n))&1;
            const Int v=(2*((f>>x)&1)-1)*(2*truth-1)*weight[x][y];
            a[j]+=v;
            by_fy[y][j]+=v;
        }
        for(int j=0;j<2*n;++j) {c[j]=-a[j];a[j]=std::abs(a[j]);}
        for(int g=0;g<normalized;++g) {
            Int score=0;
            for(int j=0;j<2*n;++j){
                if(g) c[j]+=step[g]*by_fy[flipped[g]][j];
                const Int u=a[j],v=abs_b[g][j],w=std::abs(c[j]);
                score+=std::max(2*std::max({u,v,w}),u+v+w);
            }
            if(score>best) {best=score;best_f=f;best_g=(g^(g>>1))<<1;}
        }
    }
    return {4*n*mass-best,8*n*mass,best_f,best_g};
}

int main(int argc,char **argv){
    if(argc!=2) return 2;
    const int n=std::atoi(argv[1]);
    if(n<2 || n>MaxN) return 2;
    const auto reps=canonical_first(n);
    std::vector<Int> w(n+1);
    while(std::cin>>w[0]) {
        for(int i=1;i<=n;++i) if(!(std::cin>>w[i])) return 2;
        if(*std::min_element(w.begin(),w.end())<0) return 2;
        const auto out=optimum(n,reps,w);
        std::cout<<out.numerator<<" "<<out.denominator<<" "<<out.first<<" "<<out.second
                 <<" "<<reps.size()<<"\n"<<std::flush;
    }
}
