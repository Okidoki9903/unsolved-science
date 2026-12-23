// Independent, unpruned count. Build with c++ -std=c++17 -O2 check_count.cpp.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <map>
#include <numeric>

int main() {
    constexpr int p = 11;
    std::array<int, 1 << p> orbit_bit{};
    std::map<int, int> bits;
    for (int i = 0; i < p; ++i) {
        for (int j = i + 1; j < p; ++j) {
            for (int k = j + 1; k < p; ++k) {
                const int block = (1 << i) | (1 << j) | (1 << k);
                int canonical = block;
                for (int t = 1; t < p; ++t) {
                    const int translate = ((block << t) | (block >> (p-t))) & ((1 << p) - 1);
                    canonical = std::min(canonical, translate);
                }
                if (bits.count(canonical) == 0) {
                    const int next = 1 << bits.size();
                    bits.emplace(canonical, next);
                }
                orbit_bit[block] = bits.at(canonical);
            }
        }
    }
    if (bits.size() != 15) return 1;
    int progressions = 0;
    for (int d = 1; d <= 5; ++d) {
        progressions |= orbit_bit[1 | (1 << d) | (1 << (2*d))];
    }
    std::array<int, p> order;
    std::iota(order.begin(), order.end(), 0);
    int examined = 0, valid = 0;
    do {
        if (order[1] > order.back()) continue;
        ++examined;
        int covered = 0;
        for (int i = 0; i < p; ++i) {
            const int edge = (1 << order[i]) | (1 << order[(i+1)%p]) | (1 << order[(i+2)%p]);
            covered |= orbit_bit[edge];
        }
        // A starter must hit 11 distinct edge orbits. Each untouched orbit must
        // be completed by a single fixed progression cycle.
        const int all = (1 << 15) - 1;
        if (std::bitset<15>(covered).count() == 11 &&
            ((all ^ covered) & ~progressions) == 0) ++valid;
    } while (std::next_permutation(order.begin()+1, order.end()));
    std::cout << "Undirected cyclic orders: " << examined << "\nValid starters, all missing steps: "
              << valid << "\nDecompositions for the fixed translation action: " << valid / p << '\n';
    return (examined == 1814400 && valid == 110) ? 0 : 1;
}
