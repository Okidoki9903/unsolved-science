// Independent exact decision search for prescribed numbers of insertions and
// deletions. Input consists of the 512 source point ids, one integer per point.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

constexpr int size = 6561, cap_size = 512;
using Edge = std::pair<int,int>;
using Mask = std::bitset<cap_size>;

struct Search {
    std::array<int,size> index{}, representative{};
    std::array<int,cap_size> cap{};
    std::array<std::array<int,81>,81> table{};
    std::array<std::vector<Edge>,size> secants;
    std::array<Mask,size> endpoints;
    int target = 0, budget = 0;
    std::uint64_t nodes = 0;

    int third(int x,int y) const {
        return table[x % 81][y % 81] + 81 * table[x / 81][y / 81];
    }

    explicit Search(std::istream &input) {
        index.fill(-1);
        for (int i=0;i<cap_size;++i) {
            if (!(input>>cap[i]) || cap[i]<0 || cap[i]>=size || index[cap[i]]>=0)
                throw std::runtime_error("invalid cap data");
            index[cap[i]]=i;
        }
        int extra;
        if (input>>extra) throw std::runtime_error("extra cap points");
        for (int x=0;x<81;++x)
            for (int y=0;y<81;++y)
                for (int p : {1,3,9,27})
                    table[x][y] += (6-(x/p)%3-(y/p)%3)%3*p;
        for (int i=0;i<cap_size;++i) {
            for (int j=i+1;j<cap_size;++j) {
                int q=third(cap[i],cap[j]);
                if (index[q]>=0) throw std::runtime_error("source contains a line");
                secants[q].emplace_back(i,j);
                endpoints[q].set(i);
                endpoints[q].set(j);
            }
        }
        compute_orbits();
    }

    void compute_orbits() {
        // Each generator's image on all source points is checked before use.
        std::iota(representative.begin(),representative.end(),0);
        std::vector<std::vector<int>> maps(9,std::vector<int>(size));
        for (int q=0;q<size;++q) {
            std::array<int,8> v{};
            for (int i=0,p=1;i<8;i++,p*=3) v[i]=(q/p)%3;
            for (int g=0;g<9;++g) {
                auto w=v;
                switch (g) {
                case 0: w[0]*=2; break;
                case 1: w[4]*=2; break;
                case 2: w[1]*=2; w[7]*=2; break;
                case 3: w[2]*=2; w[6]*=2; break;
                case 4: w[3]*=2; w[5]*=2; break;
                case 5: std::swap(w[3],w[5]); break;
                case 6: std::swap(w[1],w[2]); std::swap(w[6],w[7]); break;
                case 7: std::swap(w[1],w[7]); std::swap(w[2],w[6]); break;
                case 8: std::swap(w[0],w[4]); std::swap(w[2],w[6]); break;
                }
                int t=0;
                for (int i=7;i>=0;--i) t=3*t+w[i]%3;
                maps[g][q]=t;
                if ((index[q]>=0)!=(index[t]>=0))
                    throw std::runtime_error("generator does not preserve the source cap");
            }
        }
        for (int root=0;root<size;++root) {
            if (representative[root]!=root) continue;
            std::vector<int> todo{root};
            for (size_t i=0;i<todo.size();++i)
                for (const auto& map : maps) {
                    int t=map[todo[i]];
                    if (representative[t]>root) {
                        representative[t]=root; todo.push_back(t);
                    }
                }
        }
    }

    bool pair_possible(int x,int y) const {
        // Each deletion hits at most one secant of each marked point. Only a
        // vertex in both endpoint sets can simultaneously hit a pair of rows.
        int need=int(secants[x].size()+secants[y].size());
        return need-int((endpoints[x]&endpoints[y]).count())<=budget;
    }

    bool necessary(const std::vector<int>& chosen, Mask &forced) const {
        for (size_t i=0;i<chosen.size();++i)
            for (size_t j=0;j<i;++j) {
                int z=third(chosen[i],chosen[j]);
                if (std::find(chosen.begin(),chosen.end(),z)!=chosen.end()) return false;
                if (index[z]>=0) forced.set(index[z]);
            }
        Mask used=forced;
        int need=static_cast<int>(used.count());
        for (int q:chosen) {
            for (auto [x,y]:secants[q]) {
                if (!used.test(x)&&!used.test(y)) {
                    used.set(x);used.set(y);
                    if (++need>budget) return false;
                }
            }
        }
        return need<=budget;
    }

    // Vertex cover with degree-one reduction and exhaustive branching on one
    // vertex v: a cover either contains v or contains all its neighbors.
    static bool cover(const std::vector<Edge>& edges,int remaining) {
        if (edges.empty()) return remaining>=0;
        if (remaining<=0) return false;
        std::array<int,cap_size> degree{};
        Mask used;
        int packing=0;
        for (auto [x,y]:edges) {
            ++degree[x];++degree[y];
            if (!used[x]&&!used[y]) {
                used.set(x);used.set(y);
                if (++packing>remaining) return false;
            }
        }
        int pivot=-1;
        bool leaf=false;
        for (auto [x,y]:edges) {
            if (degree[x]==1 || degree[y]==1) {
                pivot=(degree[x]==1)?y:x; leaf=true; break;
            }
        }
        if (!leaf) pivot=static_cast<int>(std::max_element(degree.begin(),degree.end())-degree.begin());
        std::vector<Edge> residual;
        Mask neighbors;
        for (auto [x,y]:edges) {
            if (x==pivot) neighbors.set(y);
            else if (y==pivot) neighbors.set(x);
            else residual.emplace_back(x,y);
        }
        if (cover(residual,remaining-1)) return true;
        if (leaf || static_cast<int>(neighbors.count())>remaining) return false;
        residual.clear();
        for (auto [x,y]:edges) if (!neighbors[x]&&!neighbors[y]) residual.emplace_back(x,y);
        return cover(residual,remaining-static_cast<int>(neighbors.count()));
    }

    bool extend(std::vector<int>& chosen,const std::vector<int>& candidates) {
        ++nodes;
        if (static_cast<int>(chosen.size()+candidates.size())<target) return false;
        Mask forced;
        if (!necessary(chosen,forced)) return false;
        if (static_cast<int>(chosen.size())==target) {
            std::vector<Edge> edges;
            for (int q:chosen) for (auto [x,y]:secants[q])
                if (!forced[x]&&!forced[y]) edges.emplace_back(x,y);
            return cover(edges,budget-static_cast<int>(forced.count()));
        }
        std::vector<int> eligible;
        for (int q:candidates) {
            chosen.push_back(q);
            Mask local;
            if (necessary(chosen,local)) eligible.push_back(q);
            chosen.pop_back();
        }
        int needed=target-static_cast<int>(chosen.size());
        for (size_t i=0; i+needed<=eligible.size(); ++i) {
            int p=eligible[i];
            std::vector<int> next;
            for (size_t j=i+1;j<eligible.size();++j)
                if (pair_possible(p,eligible[j])) next.push_back(eligible[j]);
            chosen.push_back(p);
            if (extend(chosen,next)) return true;
            chosen.pop_back();
        }
        return false;
    }

    bool feasible(int k,int d) {
        target=k;budget=d;nodes=0;
        for (int q=0;q<size;++q) {
            int m=static_cast<int>(secants[q].size());
            if (index[q]>=0 || representative[q]!=q || m>budget) continue;
            std::vector<int> candidates;
            for (int p=0;p<size;++p)
                if (p!=q && index[p]<0 && static_cast<int>(secants[p].size())<=m && pair_possible(q,p))
                    candidates.push_back(p);
            std::sort(candidates.begin(),candidates.end(),[&](int a,int b) {
                return std::pair(secants[a].size(),a) > std::pair(secants[b].size(),b);
            });
            std::vector<int> chosen{q};
            if (extend(chosen,candidates)) return true;
        }
        return false;
    }
};

int main(int argc,char** argv) {
    if (argc!=2 && argc!=4) throw std::runtime_error("usage: check seed-ids.txt [insertions deletions]");
    std::ifstream input(argv[1]);
    Search s(input);
    if (argc==4) {
        int k=std::stoi(argv[2]),d=std::stoi(argv[3]);
        if(k<1 || k>512 || d<0 || d>512) throw std::runtime_error("out of range");
        std::cout<<(s.feasible(k,d)?"feasible":"excluded")<<"\n";
        return 0;
    }
    for (auto [k,d]:std::vector<Edge>{{1,3},{2,7},{3,11},{4,15},{5,17},{6,19},{7,23},{8,25},{9,26}}) {
        if (s.feasible(k,d)) throw std::runtime_error("a proposed lower bound failed");
        std::cout<<"excluded "<<k<<" insertions with "<<d<<" deletions, "<<s.nodes<<" nodes\n"<<std::flush;
    }
    if (!s.feasible(3,12)) throw std::runtime_error("positive control failed");
    std::cout<<"PASS\n";
}
