#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using Map = std::array<int, 5>;
constexpr int max_padding = 70;

struct Pair {
    int earlier_offset;
    int later_offset;
    int padding;
    int separation;
};

struct Core {
    std::string word;
    std::vector<Pair> pairs;
};

int first_nondivisor(int shift) {
    int m = 2;
    while (shift % m == 0) {
        ++m;
    }
    return m;
}

int formula(int earlier_offset, int later_offset, int padding) {
    return std::min({first_nondivisor(later_offset - earlier_offset),
                     earlier_offset + 3, padding - later_offset + 2});
}

std::vector<Map> transitions(int states, bool bijective) {
    int size = 1;
    for (int i = 0; i < states; ++i) {
        size *= states;
    }
    std::vector<Map> maps;
    for (int id = 0; id < size; ++id) {
        Map map{};
        int code = id;
        int targets = 0;
        for (int i = 0; i < states; ++i) {
            map[i] = code % states;
            targets |= 1 << map[i];
            code /= states;
        }
        if (!bijective || targets == (1 << states) - 1) {
            maps.push_back(map);
        }
    }
    return maps;
}

std::uint64_t check_size(int states, bool bijective, const std::vector<Core>& cores) {
    const auto maps = transitions(states, bijective);
    std::vector<Core> pending = cores;
    for (const auto& zero : maps) {
        std::array<Map, max_padding + 1> zero_power{};
        std::iota(zero_power[0].begin(), zero_power[0].end(), 0);
        for (int exponent = 1; exponent <= max_padding; ++exponent) {
            for (int state = 0; state < states; ++state) {
                zero_power[exponent][state] = zero[zero_power[exponent - 1][state]];
            }
        }
        for (const auto& one : maps) {
            for (auto& core : pending) {
                if (core.pairs.empty()) {
                    continue;
                }
                Map action{};
                for (int state = 0; state < states; ++state) {
                    action[state] = state;
                    for (char ch : core.word) {
                        action[state] = (ch == '0' ? zero : one)[action[state]];
                    }
                }
                std::size_t i = 0;
                while (i < core.pairs.size()) {
                    const Pair& pair = core.pairs[i];
                    auto finish = [&](int prefix) {
                        return zero_power[pair.padding - prefix][action[zero_power[prefix][0]]];
                    };
                    if (finish(pair.earlier_offset) == finish(pair.later_offset)) {
                        ++i;
                        continue;
                    }
                    assert(pair.separation <= states);
                    core.pairs[i] = core.pairs.back();
                    core.pairs.pop_back();
                }
            }
        }
    }
    std::size_t undiscovered = 0;
    std::size_t expected = 0;
    for (const auto& c : pending) {
        for (const Pair& pair : c.pairs) {
            assert(pair.separation > states);
            ++undiscovered;
        }
    }
    for (const auto& c : cores) {
        for (const Pair& pair : c.pairs) {
            expected += pair.separation > states;
        }
    }
    assert(undiscovered == expected);
    return static_cast<std::uint64_t>(maps.size()) * maps.size();
}

std::vector<std::string> binary_cores(int max_length) {
    std::vector<std::string> cores{"1"};
    for (int length = 2; length <= max_length; ++length) {
        for (int id = 0; id < (1 << (length - 2)); ++id) {
            std::string word(length, '1');
            for (int i = 1; i + 1 < length; ++i) {
                word[i] = '0' + ((id >> (i - 1)) & 1);
            }
            cores.push_back(word);
        }
    }
    return cores;
}

Core pairs_for_core(const std::string& word, int largest_padding, bool bijective) {
    Core result{word, {}};
    for (int padding = 1; padding <= largest_padding; ++padding) {
        for (int a = 0; a < padding; ++a) {
            for (int c = a + 1; c <= padding; ++c) {
                int separation = bijective ? std::max(3, first_nondivisor(c - a))
                                           : formula(a, c, padding);
                result.pairs.push_back({a, c, padding, separation});
            }
        }
    }
    return result;
}

void verify_count_formula() {
    for (int padding = 0; padding <= 70; ++padding) {
        int modulus = 1;
        for (int k = 2; k <= 9; ++k) {
            modulus = std::lcm(modulus, k - 1);
            int free_padding = padding - std::max(0, k - 3) - (k - 2);
            int terms = std::max(0, free_padding) / modulus;
            int expected = terms * (free_padding + 1) - modulus * terms * (terms + 1) / 2;
            int actual = 0;
            for (int a = 0; a < padding; ++a) {
                for (int c = a + 1; c <= padding; ++c) {
                    actual += formula(a, c, padding) >= k;
                }
            }
            assert(actual == expected);
        }
    }
}

int main() {
    std::vector<Core> small;
    for (const auto& word : binary_cores(6)) {
        small.push_back(pairs_for_core(word, 18, false));
    }
    assert(small.size() == 32);
    for (int states = 1; states <= 4; ++states) {
        auto count = check_size(states, false, small);
        std::cout << states << " states: " << count << " transition pairs, "
                  << small.size() * small.front().pairs.size() << " word pairs\n";
    }
    const std::vector<Core> late = {
        {"1", {{2, 14, 17, 5}, {3, 63, 67, 6}}},
        {"11001", {{2, 14, 17, 5}, {3, 63, 67, 6}}},
    };
    auto count = check_size(5, false, late);
    std::cout << "5 states: " << count << " transition pairs, 4 boundary word pairs\n";
    const std::vector<Core> bijective = {pairs_for_core("1", 36, true)};
    for (int states = 1; states <= 5; ++states) {
        check_size(states, true, bijective);
    }
    verify_count_formula();
    std::cout << "PASS: exhaustive complete and permutation transitions, and exact counts\n";
}
