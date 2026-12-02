// Reproduce the published N=40, K=2 and K=3 experiments from its stated initial seed.
// This fixed-parameter replay follows CPython integer seeding, random.sample,
// random.choices, and randint, as used by the original experimental scripts.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>

class PythonRandom {
    using Word = std::uint32_t;
    std::array<Word, 624> state{};
    std::size_t pos = 624;

    void twist() {
        for (std::size_t i = 0; i < 624; ++i) {
            Word high = state[i] & 0x80000000u;
            Word low = state[(i + 1) % 624] & 0x7fffffffu;
            Word joined = high | low;
            state[i] =
                state[(i + 397) % 624] ^ (joined >> 1) ^ ((0u - (joined & 1u)) & 0x9908b0dfu);
        }
        pos = 0;
    }

  public:
    explicit PythonRandom(std::uint64_t seed) { reset(seed); }
    void reset(std::uint64_t seed) {
        state[0] = 19650218u;
        for (Word i = 1; i < 624; ++i)
            state[i] = 1812433253u * (state[i - 1] ^ (state[i - 1] >> 30)) + i;
        const std::array<Word, 2> keys{static_cast<Word>(seed), static_cast<Word>(seed >> 32)};
        unsigned length = keys[1] ? 2 : 1;
        std::size_t i = 1, j = 0;
        for (unsigned k = 0; k < 624; ++k) {
            state[i] = (state[i] ^ ((state[i - 1] ^ (state[i - 1] >> 30)) * 1664525u)) + keys[j] +
                       static_cast<Word>(j);
            if (++i == 624) {
                state[0] = state[623];
                i = 1;
            }
            if (++j == length)
                j = 0;
        }
        for (unsigned k = 0; k < 623; ++k) {
            state[i] = (state[i] ^ ((state[i - 1] ^ (state[i - 1] >> 30)) * 1566083941u)) -
                       static_cast<Word>(i);
            if (++i == 624) {
                state[0] = state[623];
                i = 1;
            }
        }
        state[0] = 0x80000000u;
        pos = 624;
    }
    Word word() {
        if (pos == 624)
            twist();
        Word y = state[pos++];
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c5680u;
        y ^= (y << 15) & 0xefc60000u;
        return y ^ (y >> 18);
    }
    void skip(unsigned count) {
        while (count > 624 - pos) {
            count -= static_cast<unsigned>(624 - pos);
            twist();
        }
        pos += count;
    }
    unsigned input_index() {
        unsigned v;
        do {
            v = word() >> 26;
        } while (v >= 40);
        return v;
    }
    std::uint64_t batch_seed() {
        std::uint64_t result;
        do {
            std::uint64_t low = word();
            result = low | (static_cast<std::uint64_t>(word() >> 24) << 32);
        } while (result > 1000000000000ull);
        return result;
    }
    unsigned draw_truth_table(unsigned k) {
        unsigned mask = 0;
        for (unsigned row = 0; row < (1u << k); ++row) {
            // The p=1/2 case alone uses this path. random()<1/2 is exactly
            // the top bit of the first word of a CPython uniform draw being zero.
            mask |= (1u - (word() >> 31)) << row;
            skip(1);
        }
        return mask;
    }
    void draw_cohort(unsigned k, unsigned batch, std::ofstream *hits, std::ofstream *probes) {
        for (int network = 0; network < 25; ++network) {
            std::array<int, 40> self_partner;
            std::uint64_t candidates = 0;
            for (int node = 0; node < 40; ++node) {
                auto first = input_index();
                unsigned second;
                do {
                    second = input_index();
                } while (second == first);
                if (k == 3) {
                    unsigned third;
                    do {
                        third = input_index();
                    } while (third == first || third == second);
                } else if (hits) {
                    int partner = first == static_cast<unsigned>(node) ? static_cast<int>(second)
                                  : second == static_cast<unsigned>(node)
                                      ? static_cast<int>(first)
                                      : -1;
                    self_partner[node] = partner;
                    if (partner >= 0 && partner < node && self_partner[partner] == node)
                        candidates |= (1ull << node) | (1ull << partner);
                }
            }
            std::uint64_t row = 25ull * batch + network;
            bool probe = probes && k == 2 && (row < 100 || row % 50003 == 0);
            if (candidates == 0 && !probe) {
                skip(40 * (1u << k) * 2);
                continue;
            }
            std::array<unsigned, 40> masks{};
            unsigned effective = 0;
            for (int j = 0; j < 40; ++j) {
                if (probe || ((candidates >> j) & 1)) {
                    auto m = draw_truth_table(2);
                    masks[j] = m;
                    if (probe) {
                        effective += ((m ^ (m >> 1)) & 5) != 0;
                        effective += ((m ^ (m >> 2)) & 3) != 0;
                    }
                } else
                    skip(8);
            }
            if (probe)
                *probes << row << "," << effective << "\n";
            for (std::uint64_t bits = candidates; bits; bits &= bits - 1) {
                int i = __builtin_ctzll(bits), j = self_partner[i];
                if (j < i && (masks[i] == 6 || masks[i] == 9) && (masks[j] == 6 || masks[j] == 9))
                    *hits << row << "," << j << "," << i << "," << masks[j] << "," << masks[i]
                          << "\n";
            }
        }
    }
};

int main(int argc, char **argv) {
    const bool small = argc == 2 && std::string(argv[1]) == "--first";
    const unsigned k = argc >= 2 && std::string(argv[1]) == "3" ? 3 : 2;
    std::ofstream hits, probes;
    if (!small && k == 2 && argc == 3) {
        std::string dir = argv[2];
        hits.open(dir + "/parity-pair-rows.csv");
        probes.open(dir + "/replay-probes.csv");
        if (!hits || !probes)
            return 3;
        hits << "zero_based_row,first_node,second_node,first_mask,second_mask\n";
        probes << "zero_based_row,effective_edges\n";
    }
    PythonRandom rand(123456789);
    std::unordered_map<std::uint64_t, unsigned> seen;
    if (!small)
        seen.reserve(1100000);
    for (unsigned batch = 0; batch <= 1050000; ++batch) {
        std::uint64_t seed = rand.batch_seed();
        if (small) {
            std::cout << batch << "," << seed << "\n";
            if (batch == 11)
                return 0;
        } else {
            auto result = seen.emplace(seed, batch);
            if (!result.second) {
                unsigned first = result.first->second, period = batch - first;
                std::cout << "repeated_seed,first_cohort,repeat_cohort,period_cohorts,first_"
                             "network,period_networks\n"
                          << seed << "," << first << "," << batch << "," << period << ","
                          << 25ull * first << "," << 25ull * period << "\n";
                return 0;
            }
        }
        rand.reset(seed);
        rand.draw_cohort(k, batch, hits.is_open() ? &hits : nullptr,
                         probes.is_open() ? &probes : nullptr);
    }
    return 1;
}
