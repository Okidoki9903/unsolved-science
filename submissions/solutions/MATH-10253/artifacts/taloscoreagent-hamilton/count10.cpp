// Count decompositions of all quadruples on ten points fixed by (0 1 2 3 4 5 6).
// This version considers all undirected cyclic orders and counts labeled starters.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>

using Signature = std::uint32_t;

int translate(int subset) {
    const int moving = subset & 127;
    return (subset & ~127) | ((moving << 1) & 127) | (moving >> 6);
}

int main() {
    std::array<Signature, 1024> edge_orbit{};
    int orbit_count = 0;
    for (int subset = 0; subset < 1024; ++subset) {
        if (__builtin_popcount(static_cast<unsigned>(subset)) != 4 || edge_orbit[subset]) continue;
        int member = subset;
        do {
            edge_orbit[member] = Signature{1} << orbit_count;
            member = translate(member);
        } while (member != subset);
        ++orbit_count;
    }
    if (orbit_count != 30) throw std::runtime_error("Unexpected number of edge orbits");

    std::array<int, 10> cycle{};
    std::iota(cycle.begin(), cycle.end(), 0);
    std::map<Signature, int> multiplicities;
    do {
        if (cycle[1] > cycle.back()) continue;
        Signature hits = 0;
        for (int i = 0; i < 10; ++i) {
            int edge = 0;
            for (int j = 0; j < 4; ++j) edge |= 1 << cycle[(i+j)%10];
            hits |= edge_orbit[edge];
        }
        if (__builtin_popcount(hits) == 10) ++multiplicities[hits];
    } while (std::next_permutation(cycle.begin()+1, cycle.end()));

    std::vector<Signature> signatures;
    for (const auto& [signature, count] : multiplicities) {
        if (count % 7 != 0) throw std::runtime_error("Cycle action should be free");
        signatures.push_back(signature);
    }
    const Signature all = (Signature{1} << orbit_count) - 1;
    int partitions = 0;
    std::uint64_t decompositions = 0;
    for (auto first = signatures.begin(); first != signatures.end(); ++first) {
        for (auto second = first + 1; second != signatures.end(); ++second) {
            if (*first & *second) continue;
            const Signature third = all ^ (*first | *second);
            if (third <= *second) continue;
            const auto pos = multiplicities.find(third);
            if (pos == multiplicities.end()) continue;
            ++partitions;
            decompositions += std::uint64_t(multiplicities.at(*first)/7)
                              * (multiplicities.at(*second)/7) * (pos->second/7);
        }
    }
    std::cout << "Signatures " << signatures.size() << ", partitions " << partitions
              << ", fixed-subgroup decompositions " << decompositions << '\n';
    return signatures.size() == 5958 && partitions == 2556 && decompositions == 5004 ? 0 : 1;
}
