#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using Bits = std::uint32_t;
using Pair = std::pair<int,int>;
using Pattern = std::array<Bits,3>;
using Five = std::array<int,5>;
constexpr int kOrbits = 8;

struct Solver {
    int count;
    std::array<std::array<int,kOrbits>,kOrbits> gap{};
    std::array<std::array<int,kOrbits>,kOrbits> variable{};
    std::vector<Pair> pairs;
    std::vector<std::set<Pattern>> triggers;
    std::vector<int> choice;
    std::array<Bits,3> assigned{};
    bool globally_invalid = false;
    unsigned long long survivors = 0;

    void prepare() {
        for (int b=1; b<count; ++b) {
            for (int a=0; a<b; ++a) {
                const bool pinned = a==0 || (a==1 && b==2 && gap[0][1]==2);
                variable[a][b] = -1;
                if (!pinned && gap[a][b]<2) {
                    variable[a][b] = static_cast<int>(pairs.size());
                    pairs.emplace_back(a,b);
                }
            }
        }
        choice.resize(pairs.size());
        triggers.resize(pairs.size());
    }

    void constrain(Five vertices, bool red) {
        std::vector<unsigned> possible(pairs.size(), 7);
        for (int v=1; v<5; ++v) {
            const int b=vertices[v]/3, last_color=vertices[v]%3;
            for (int u=0; u<v; ++u) {
                const int a=vertices[u]/3, first_color=vertices[u]%3;
                if (a==b) {
                    if (!red) {
                        return;
                    }
                    continue;
                }
                if (gap[a][b]==2) {
                    if (red) {
                        return;
                    }
                    continue;
                }
                const unsigned equal=1U<<((last_color-first_color+3)%3);
                const unsigned mask = red==(gap[a][b]==1) ? equal : (7^equal);
                const int id=variable[a][b];
                if (id<0) {
                    if ((mask & 1U)==0) {
                        return;
                    }
                } else {
                    possible[id] &= mask;
                    if (!possible[id]) {
                        return;
                    }
                }
            }
        }
        Pattern forbidden_values{};
        int trigger=-1;
        for (unsigned i=0; i<possible.size(); ++i) {
            if (possible[i]!=7) {
                trigger=static_cast<int>(i);
                for (int value=0; value<3; ++value) {
                    if (!(possible[i]&(1U<<value))) {
                        forbidden_values[value] |= Bits(1)<<i;
                    }
                }
            }
        }
        if (trigger==-1) {
            globally_invalid=true;
        } else {
            triggers[trigger].insert(forbidden_values);
        }
    }

    void subsets(Five& vertices, int depth, int next) {
        if (depth==5) {
            constrain(vertices,true);
            constrain(vertices,false);
            return;
        }
        for (int v=next; v<=3*count-(5-depth); ++v) {
            vertices[depth]=v;
            subsets(vertices,depth+1,v+1);
        }
    }

    void dfs(unsigned k) {
        if (k==pairs.size()) {
            ++survivors;
            std::cout << " witness";
            for (int b=1; b<count; ++b) {
                for (int a=0; a<b; ++a) {
                    std::cout << ' ' << (variable[a][b]<0 ? 0 : choice[variable[a][b]]);
                }
            }
            std::cout << '\n';
            return;
        }
        const Bits mask=Bits(1)<<k;
        for (int value=0; value<3; ++value) {
            assigned[value] |= mask;
            bool monochromatic=false;
            for (const Pattern& blocked : triggers[k]) {
                if (!((blocked[0]&assigned[0]) | (blocked[1]&assigned[1]) | (blocked[2]&assigned[2]))) {
                    monochromatic=true;
                    break;
                }
            }
            if (!monochromatic) {
                choice[k]=value;
                dfs(k+1);
            }
            assigned[value] ^= mask;
        }
    }

    void run() {
        prepare();
        Five vertices{};
        subsets(vertices,0,0);
        if (!globally_invalid) {
            dfs(0);
        }
        std::cout << "patterns";
        for (const auto& group : triggers) {
            std::cout << ' ' << group.size();
        }
        std::cout << " survivors " << survivors << '\n';
    }
};

int main(int argc, char** argv) {
    if (argc < 2 || (argc-2)%3 != 0) {
        return 2;
    }
    Solver s{};
    s.count=std::stoi(argv[1]);
    if (s.count<3 || s.count>kOrbits) {
        return 2;
    }
    for (int k=2; k<argc; k+=3) {
        const int a=std::stoi(argv[k]), b=std::stoi(argv[k+1]), d=std::stoi(argv[k+2]);
        if (a<0 || b<=a || b>=s.count || d<1 || d>2 || (a==0 && d==2 && b!=1)) {
            return 2;
        }
        s.gap[a][b]=d;
    }
    s.run();
}
