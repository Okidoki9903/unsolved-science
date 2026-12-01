// Read six rank counts per line. Print 1 if a six-point family realizes them.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>

using Mask = std::uint64_t;
using Counts = std::array<int, 7>;
std::array<Mask, 7> layers{};
std::array<std::array<Mask, 6>, 64> proper_containing{};
std::array<std::array<int, 21>, 21> choose{};

bool independent(Mask family) {
    for (Mask rest = family; rest; rest &= rest - 1) {
        int s = std::countr_zero(rest);
        bool has_private_point = false;
        for (int i = 0; i < 6; ++i) {
            if ((s & (1 << i)) && !(family & proper_containing[s][i])) {
                has_private_point = true;
                break;
            }
        }
        if (!has_private_point) return false;
    }
    return true;
}

bool can_complete(Mask selected, Mask available, Counts needed) {
    for (;;) {
        // Independence is hereditary. An illegal addition stays illegal.
        for (Mask rest = available; rest; rest &= rest - 1) {
            Mask bit = rest & -rest;
            if (!independent(selected | bit)) available &= ~bit;
        }
        Mask forced = 0;
        int branch_rank = 0;
        int best_cost = std::numeric_limits<int>::max();
        for (int k = 1; k <= 6; ++k) {
            if (needed[k] == 0) {
                available &= ~layers[k];
                continue;
            }
            Mask options = available & layers[k];
            int count = std::popcount(options);
            if (count < needed[k]) return false;
            if (count == needed[k]) {
                forced |= options;
                needed[k] = 0;
            } else if (choose[count][needed[k]] < best_cost) {
                best_cost = choose[count][needed[k]];
                branch_rank = k;
            }
        }
        if (forced) {
            selected |= forced;
            available &= ~forced;
            if (!independent(selected)) return false;
            continue;
        }
        if (!branch_rank) return true;
        Mask options = available & layers[branch_rank];
        Mask bit = options & -options;
        available &= ~bit;
        Counts after_inclusion = needed;
        --after_inclusion[branch_rank];
        if (can_complete(selected | bit, available, after_inclusion)) return true;
        // Continue with the exclusion branch.
    }
}

bool exists(Counts counts) {
    for (int k = 1; k <= 6; ++k) {
        if (counts[k] < 0 || counts[k] > std::popcount(layers[k])) return false;
    }
    Mask selected = 0;
    Mask available = ~Mask(1);  // bit zero denotes the excluded empty set
    for (int i = 0; i < counts[1]; ++i) selected |= Mask(1) << (1 << i);
    counts[1] = 0;
    available &= ~layers[1];
    // A permutation can place the singletons first. In their absence we
    // can place one member of the first occupied rank on the initial points.
    if (!selected) {
        for (int k = 2; k <= 6; ++k) {
            if (counts[k]) {
                Mask bit = Mask(1) << ((1 << k) - 1);
                selected |= bit;
                available &= ~bit;
                --counts[k];
                break;
            }
        }
    }
    return can_complete(selected, available, counts);
}

int main() {
    for (int s = 1; s < 64; ++s) {
        layers[std::popcount(static_cast<unsigned>(s))] |= Mask(1) << s;
        for (int t = (s - 1) & s; t; t = (t - 1) & s) {
            for (int i = 0; i < 6; ++i) {
                if (t & (1 << i)) proper_containing[s][i] |= Mask(1) << t;
            }
        }
    }
    for (int n = 0; n <= 20; ++n) {
        choose[n][0] = choose[n][n] = 1;
        for (int k = 1; k < n; ++k) choose[n][k] = choose[n-1][k-1] + choose[n-1][k];
    }
    Counts counts{};
    while (std::cin >> counts[1]) {
        for (int k = 2; k <= 6; ++k) if (!(std::cin >> counts[k])) return 2;
        std::cout << exists(counts) << '\n';
    }
}
