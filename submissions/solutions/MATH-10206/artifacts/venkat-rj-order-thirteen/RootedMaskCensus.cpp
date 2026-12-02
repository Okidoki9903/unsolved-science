#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using MaskFamily = uint64_t;
using Graph = std::vector<unsigned>;
constexpr unsigned maxOrder = 12;
using Colors = std::array<unsigned, 4>;

struct Limit {};
struct Results {
    MaskFamily yes = 0;
    MaskFamily no = 0;
};

// Each bit represents a different neighborhood for an already colored root.
// Color zero belongs to the root. Other colors remain interchangeable.
// The isolated vertex contributes one legal move that does not change any list.

class MaskGame {
    const Graph &edges;
    const unsigned palette;
    const size_t cap;
    const std::array<MaskFamily, maxOrder> forbidden;
    std::array<std::unordered_map<uint64_t, Results>, 2> memo;

    MaskFamily wins(Colors colors, unsigned uncolored, bool alice, bool isolate, MaskFamily wanted) {
        if (!wanted || !uncolored) return wanted;
        std::sort(colors.begin()+1, colors.begin()+palette);
        uint64_t key = isolate;
        for (unsigned c=0;c<palette;++c) key = (key<<edges.size()) | colors[c];
        auto &table = memo[alice];
        auto [entry, inserted] = table.try_emplace(key);
        if (inserted && table.size()+memo[!alice].size()>cap) throw Limit{};
        // Recursive calls can grow this table, but rehash leaves references valid.
        Results &result = entry->second;
        MaskFamily unknown = wanted & ~(result.yes | result.no);
        if (!unknown) return wanted & result.yes;

        std::array<unsigned,maxOrder> legal{};
        std::array<MaskFamily,maxOrder> aAllowed{};
        // First compute lists without the root restriction. A root edge
        // removes color zero, potentially changing a safe list to a risky one.
        MaskFamily risk=0, bad=0;
        for (unsigned todo=uncolored;todo;todo&=todo-1) {
            unsigned v=__builtin_ctz(todo);
            for (unsigned c=0;c<palette;++c)
                if (!(edges[v]&colors[c])) legal[v] |= 1u<<c;
            if (!legal[v]) { result.no |= unknown; return wanted & result.yes; }
            if (legal[v]&1) aAllowed[v]=unknown & ~forbidden[v];
            const unsigned count=__builtin_popcount(legal[v]);
            const unsigned degree=__builtin_popcount(edges[v]&uncolored);
            if (legal[v]==1) bad |= forbidden[v];
            if (count<=degree) risk |= unknown;
            else if (count==degree+1 && (legal[v]&1)) risk |= forbidden[v];
        }
        result.no |= unknown & bad;
        result.yes |= unknown & ~bad & ~risk;
        unknown &= risk & ~bad;
        if (!unknown) return wanted & result.yes;

        if (!alice) {
            MaskFamily attack=0;
            for (unsigned todo=uncolored;todo;todo&=todo-1) {
                unsigned v=__builtin_ctz(todo);
                const unsigned ordinary=legal[v]&~1u;
                if (ordinary && (ordinary&(ordinary-1))) continue;
                const MaskFamily singleton=legal[v]==1 ? aAllowed[v]
                    : ((legal[v]&1) ? forbidden[v] : unknown);
                if (!(singleton&unknown)) continue;
                for (unsigned rest=edges[v]&uncolored;rest;rest&=rest-1) {
                    unsigned u=__builtin_ctz(rest);
                    if (legal[v]==1) attack |= singleton & aAllowed[u];
                    else if (legal[u]&ordinary) attack |= singleton;
                }
            }
            result.no |= unknown & attack;
            unknown &= ~attack;
            if (!unknown) return wanted & result.yes;
        }

        // Alice needs one successful reply for each bit. Bob eliminates a bit
        // as soon as he has a legal move that defeats Alice there.
        const auto checkChild=[&](Colors chosen,unsigned remaining,bool isolateRemaining,MaskFamily available) {
            available &= unknown;
            if (!available) return;
            MaskFamily childWins=wins(chosen,remaining,!alice,isolateRemaining,available);
            if (alice) {
                result.yes |= childWins;
                unknown &= ~childWins;
            } else {
                MaskFamily defeats=available&~childWins;
                result.no |= defeats;
                unknown &= ~defeats;
            }
        };
        if (isolate) checkChild(colors,uncolored,false,unknown);
        for (unsigned todo=uncolored;todo&&unknown;todo&=todo-1) {
            unsigned v=__builtin_ctz(todo);
            for (unsigned m=legal[v];m&&unknown;m&=m-1) {
                unsigned c=__builtin_ctz(m);
                if (c>1&&colors[c]==colors[c-1]) continue;
                auto next=colors;
                next[c]|=1u<<v;
                checkChild(next,uncolored^(1u<<v),isolate,c==0?aAllowed[v]:unknown);
            }
        }
        if (alice) result.no |= unknown;
        else result.yes |= unknown;
        return wanted & result.yes;
    }
public:
    MaskGame(const Graph &edges,unsigned palette,size_t cap,
             const std::array<MaskFamily,maxOrder> &forbidden)
        : edges(edges),palette(palette),cap(cap),forbidden(forbidden) {}

    MaskFamily play(bool alice,bool isolate,MaskFamily wanted=~MaskFamily{0}) {
        return wins({},(1u<<edges.size())-1,alice,isolate,wanted);
    }
};

void edge(Graph &g,unsigned u,unsigned v) {
    g[u]|=1u<<v;
    g[v]|=1u<<u;
}

std::array<MaskFamily,maxOrder> family(unsigned n,unsigned variable,unsigned fixed) {
    std::array<MaskFamily,maxOrder> forbidden{};
    unsigned index=0;
    for (unsigned v=0;v<n;++v) {
        if (!(variable&(1u<<v))) {
            if (fixed&(1u<<v)) forbidden[v]=~MaskFamily{0};
            continue;
        }
        for (unsigned i=0;i<64;++i)
            if (i&(1u<<index)) forbidden[v]|=MaskFamily{1}<<i;
        ++index;
    }
    if (index!=6) std::abort();
    return forbidden;
}

unsigned unpack(unsigned variable,unsigned fixed,unsigned id) {
    for (unsigned i=0,m=variable;m;m&=m-1,++i)
        if (id&(1u<<i)) fixed|=m&-m;
    return fixed;
}

bool connected(const Graph &g) {
    unsigned fringe=1, reached=1;
    while (fringe) {
        unsigned v=__builtin_ctz(fringe);
        fringe&=fringe-1;
        unsigned next=g[v]&~reached;
        reached|=next;
        fringe|=next;
    }
    return reached==(1u<<g.size())-1;
}

Graph readGraph6(const std::string &line, unsigned n) {
    if (line.empty() || unsigned(line[0]-'?')!=n || line.size()!=1+(n*(n-1)/2+5)/6)
        throw std::invalid_argument("graph6 order or length");
    Graph g(n);
    unsigned index=0;
    for(unsigned v=1;v<n;++v)for(unsigned u=0;u<v;++u,++index)
        if ((line[1+index/6]-'?') & (32u>>(index%6))) edge(g,u,v);
    return g;
}

int main(int argc,char **argv) {
    if (argc<3 || argc>4) return 2;
    const unsigned shard=std::atoi(argv[1]), sharding=std::atoi(argv[2]);
    const unsigned order=argc==4 ? std::atoi(argv[3]) : 11;
    if (shard>=sharding || (order!=11 && order!=12)) return 2;
    const bool isolate=order==11;
    uint64_t cases=0,wins=0,retries[2]{};
    unsigned index=0,graphs=0,automaticallySafe=0;
    std::string line;
    while(std::cin>>line) {
        if (index++%sharding!=shard) continue;
        Graph g=readGraph6(line,order);
        if (!connected(g)) return 2;
        if (std::none_of(g.begin(), g.end(), [](unsigned mask) { return __builtin_popcount(mask) >= 3; })) {
            ++automaticallySafe;
            continue;
        }
        ++graphs;
        std::array<unsigned,maxOrder> degreeOrder{};
        for(unsigned v=0;v<order;++v)degreeOrder[v]=v;
        std::stable_sort(degreeOrder.begin(),degreeOrder.begin()+order,[&](unsigned a,unsigned b){
           return __builtin_popcount(g[a])<__builtin_popcount(g[b]);
        });
        unsigned variable=0;
        for(unsigned i=0;i<6;++i)variable|=1u<<degreeOrder[i];
        const unsigned remaining=((1u<<g.size())-1)^variable;
        std::vector<std::pair<unsigned,unsigned>> twins;
        for(unsigned v=1;v<g.size();++v)for(unsigned u=0;u<v;++u) {
            unsigned pair=(1u<<u)|(1u<<v);
            if((g[u]&~pair)==(g[v]&~pair))twins.emplace_back(u,v);
        }
        for(unsigned fixed=remaining;;fixed=(fixed-1)&remaining) {
            auto forbidden=family(g.size(),variable,fixed);
            MaskFamily wanted=~MaskFamily{0};
            // A twin swap changes only which root mask names this graph.
            for(auto [u,v]:twins) wanted &= ~(~forbidden[u]&forbidden[v]);
            if(wanted) {
                cases+=__builtin_popcountll(wanted);
                MaskFamily lower=0, high=0;
                try { lower=MaskGame(g,3,250000,forbidden).play(false,isolate,wanted); }
                catch(const Limit&) {
                    ++retries[0];
                    lower=MaskGame(g,3,SIZE_MAX,forbidden).play(false,isolate,wanted);
                }
                wins+=__builtin_popcountll(lower);
                try { high=MaskGame(g,4,250000,forbidden).play(false,isolate,lower); }
                catch(const Limit&) {
                    ++retries[1];
                    high=MaskGame(g,4,SIZE_MAX,forbidden).play(false,isolate,lower);
                }
                if(MaskFamily reversal=lower&~high) {
                    std::cout<<"rooted reversal "<<line<<" root "<<unpack(variable,fixed,__builtin_ctzll(reversal))
                             <<" isolate "<<isolate<<std::endl;
                    return 1;
                }
            }
            if(!fixed)break;
        }
        if(graphs%200==0) std::cout<<"progress "<<graphs<<' '<<cases<<' '<<wins<<' '
                                  <<retries[0]<<' '<<retries[1]<<std::endl;
    }
    std::cout<<"end "<<graphs<<' '<<cases<<' '<<wins<<' '<<retries[0]<<' '<<retries[1]<<' '
             <<automaticallySafe<<std::endl;
}
