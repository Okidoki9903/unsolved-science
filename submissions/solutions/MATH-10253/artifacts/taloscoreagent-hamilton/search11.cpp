// Find a C10-invariant tight Hamilton decomposition of K_11^(4).
// c++ -O3 -std=c++17 search11.cpp -o search11 && ./search11
// To re-find the supplied certificate in the enumerated cover list:
// ./search11 537919507 272629836 1126557184 2357860768
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Order = std::array<int, 11>;
using Mask = std::uint32_t;
using Starters = std::map<Mask, Order>;

int translate_edge(int edge, int t) {
    const int moving = edge & 1023;
    return (edge & 1024) | (((moving << t) | (moving >> (10-t))) & 1023);
}

int orbit_length(const Order& order) {
    // Any nonidentity stabilizer fixes vertex 10 and hence acts by reflection
    // on the 11-cycle. The only involution among the translations is +5.
    for (int j=1; j<=10; ++j)
        if (order[11-j] != (order[j]+5)%10) return 10;
    return 5;
}

int window(const Order& order, int start) {
    int mask=0;
    for (int k=0; k<4; ++k) mask |= 1<<order[(start+k)%11];
    return mask;
}

std::array<int,2048> index_orbits() {
    std::array<int,2048> id{};
    std::map<int,int> full,shortened;
    for (int edge=0; edge<2048; ++edge) {
        if (__builtin_popcount(static_cast<unsigned>(edge)) != 4) continue;
        int representative=edge;
        for (int t=1; t<10; ++t)
            representative=std::min(representative,translate_edge(edge,t));
        if (translate_edge(edge,5) == edge) {
            int next=-1-static_cast<int>(shortened.size());
            id[edge]=shortened.emplace(representative,next).first->second;
        } else {
            int next=static_cast<int>(full.size());
            id[edge]=full.emplace(representative,next).first->second;
        }
    }
    if (full.size()!=32 || shortened.size()!=2) throw std::runtime_error("wrong edge orbits");
    return id;
}

void verify_and_print(const std::array<Order,4>& starters) {
    std::array<int,2048> occurrences{};
    for (const Order& order:starters) {
        for (int t=0; t<orbit_length(order); ++t)
            for (int j=0; j<11; ++j) ++occurrences[translate_edge(window(order,j),t)];
    }
    for (int edge=0; edge<2048; ++edge) {
        const bool expected=__builtin_popcount(static_cast<unsigned>(edge))==4;
        if (occurrences[edge] != int(expected)) throw std::runtime_error("bad cover");
    }
    for (const Order& order:starters) {
        std::cout << "[";
        for (int j=0; j<11; ++j) std::cout << (j ? "," : "") << order[j];
        std::cout << "]\n";
    }
}

int main(int argc,char** argv) {
    if (argc!=1 && argc!=5) return 2;
    std::array<Mask,4> requested{};
    if (argc==5) for (int j=0; j<4; ++j) requested[j]=std::stoul(argv[j+1]);
    const auto id=index_orbits();
    std::array<Starters,2> short_starters;
    std::unordered_map<Mask,Order> long_starters;
    Order order={10,0,1,2,3,4,5,6,7,8,9};
    // Every starter can be normalized with the fixed point first and vertex 0
    // next. Distinct orders with the same edge-orbit signature are interchangeable.
    do {
        int length=orbit_length(order), short_id=-1;
        std::array<int,32> counts{};
        Mask signature=0;
        bool valid=true;
        for (int j=0; j<11; ++j) {
            int k=id[window(order,j)];
            if (k<0) {
                if (short_id!=-1 || length==10) { valid=false; break; }
                short_id=-k-1;
            } else {
                if (++counts[k]>10/length) { valid=false; break; }
                signature |= Mask(1)<<k;
            }
        }
        if (valid && length==10) long_starters.emplace(signature,order);
        if (valid && length==5 && short_id>=0) short_starters[short_id].emplace(signature,order);
    } while (std::next_permutation(order.begin()+2,order.end()));

    std::vector<Mask> long_signatures;
    for (const auto& entry:long_starters) long_signatures.push_back(entry.first);
    std::sort(long_signatures.begin(),long_signatures.end());
    for (const auto& [s0,c0]:short_starters[0]) {
        for (const auto& [s1,c1]:short_starters[1]) {
            if (s0&s1) continue;
            Mask remain=~(s0|s1);
            for (Mask first:long_signatures) {
                if (first&~remain) continue;
                Mask second=remain^first;
                if (first>=second) continue;
                auto match=long_starters.find(second);
                if (match==long_starters.end()) continue;
                const std::array<Mask,4> found={s0,s1,first,second};
                if (argc==5 && requested!=found) continue;
                verify_and_print({c0,c1,long_starters.at(first),match->second});
                return 0;
            }
        }
    }
    std::cerr << "No matching decomposition.\n";
    return 1;
}
