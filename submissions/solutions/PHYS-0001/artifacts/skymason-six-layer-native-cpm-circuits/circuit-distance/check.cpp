/* Exact bounded search from a complete flat Stim DEM.
   Zero-syndrome proper subsets are unnecessary for minimum logical witnesses.
   A live detector must be hit by some selected remaining fault. Branch on
   the first such fault; later siblings exclude earlier ones. */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using U=uint64_t;
using Bits=std::array<U,13>;
struct Fault { Bits d{}; U l=0,h=0; std::vector<int> s; bool root=false; };
struct Solver {
    int nd, nf, limbs;
    std::vector<Fault> f;
    std::vector<std::vector<int>> by;
    std::vector<unsigned char> ban;
    std::vector<int> roots, chosen, answer;
    std::unordered_multimap<U,int> exact;
    U nodes=0;
    static U mix(U x) {
        x+=0x9e3779b97f4a7c15ULL;
        x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
        x=(x^(x>>27))*0x94d049bb133111ebULL;
        return x^(x>>31);
    }
    explicit Solver(std::istream &in){
        if(!(in>>nd>>nf) || nd<1 || nd>13*64 || nf<1)throw std::runtime_error("bad dimensions");
        limbs=(nd+63)/64;
        f.resize(nf);by.resize(nd);ban.resize(nf);
        std::vector<int> degree(nd),perm(nd),inv(nd);
        for(int i=0;i<nf;i++){
            int r,m; if(!(in>>r>>f[i].l>>m) || m<0 || m>nd)throw std::runtime_error("bad row");
            f[i].root=r; if(r)roots.push_back(i);
            while(m--){
                int j; if(!(in>>j) || j<0 || j>=nd)throw std::runtime_error("bad detector");
                f[i].s.push_back(j);degree[j]++;
            }
        }
        std::iota(perm.begin(),perm.end(),0);
        std::stable_sort(perm.begin(),perm.end(),[&](int a,int b){return degree[a]<degree[b];});
        for(int j=0;j<nd;j++)inv[perm[j]]=j;
        exact.reserve(nf);
        for(int i=0;i<nf;i++){
            for(int j:f[i].s){
                j=inv[j]; f[i].d[j/64]^=U(1)<<(j%64); f[i].h^=mix(j);by[j].push_back(i);
            }
            exact.emplace(f[i].h,i);
        }
    }
    bool search(const Bits &d,U l,U h,int left){
        ++nodes;
        int j=-1;
        for(int u=0;u<limbs;u++)if(d[u]){j=64*u+std::countr_zero(d[u]);break;}
        if(j<0){
            if(!l)return false;
            answer=chosen;return true;
        }
        if(!left)return false;
        if(left==1){
            auto [i,e]=exact.equal_range(h);
            for(;i!=e;++i){
                int a=i->second;
                if(!ban[a] && (l^f[a].l) && d==f[a].d){
                    answer=chosen;answer.push_back(a);return true;
                }
            }
            return false;
        }
        std::vector<int> siblings;
        for(int a:by[j])if(!ban[a]){
            ban[a]=1; chosen.push_back(a); siblings.push_back(a);
            Bits v{};
            for(int u=0;u<limbs;u++)v[u]=d[u]^f[a].d[u];
            if(search(v,l^f[a].l,h^f[a].h,left-1))return true;
            chosen.pop_back();
        }
        for(int a:siblings)ban[a]=0;
        return false;
    }
    bool run(int bound){
        for(int a:roots){
            ban[a]=1;chosen={a};
            if(search(f[a].d,f[a].l,f[a].h,bound-1))return true;
            ban[a]=0;
        }
        return false;
    }
};
int main(int argc,char**argv){
    if(argc<3 || argc>4) return 2;
    std::ifstream in(argv[1]); int bound=std::stoi(argv[2]);
    if(bound<1)return 2;
    Solver s(in);
    if(argc==4 && std::string(argv[3])=="--all-roots"){
        s.roots.resize(s.nf);std::iota(s.roots.begin(),s.roots.end(),0);
    }
    bool yes=s.run(bound);
    std::cout<<"{\"bound\":"<<bound<<",\"rows\":"<<s.nf<<",\"roots\":"<<s.roots.size()
             <<",\"nodes\":"<<s.nodes<<",\"witness_rows\":[";
    for(size_t j=0;j<s.answer.size();j++)std::cout<<(j?",":"")<<s.answer[j];
    std::cout<<"]}"<<std::endl;
    return yes?10:0;
}
