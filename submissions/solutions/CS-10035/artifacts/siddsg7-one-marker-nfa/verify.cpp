#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Rows = std::array<unsigned, 5>;

Rows multiply(const Rows& left, const Rows& right, int states) {
    Rows product{};
    for (int i = 0; i < states; ++i) {
        unsigned middle = left[i];
        while (middle) {
            product[i] |= right[std::countr_zero(middle)];
            middle &= middle - 1;
        }
    }
    return product;
}

Rows power(Rows base, int exponent, int states) {
    Rows result{};
    for (int i = 0; i < states; ++i) {
        result[i] = 1U << i;
    }
    while (exponent) {
        if (exponent % 2) {
            result = multiply(result, base, states);
        }
        exponent /= 2;
        if (exponent) {
            base = multiply(base, base, states);
        }
    }
    return result;
}

int lcm_prefix(int states) {
    int result = 1;
    for (int d = 2; d <= states; ++d) {
        result = std::lcm(result, d);
    }
    return result;
}

int transient_bound(int states) {
    return (states - 1) * (states - 1) + 1;
}

struct Relabel {
    std::array<int, 5> targets{};
    std::array<unsigned, 32> row_map{};
};

std::vector<Relabel> rooted_permutations(int states) {
    std::vector<Relabel> relabelings;
    std::array<int, 5> labels{0, 1, 2, 3, 4};
    do {
        Relabel mapping;
        for (int i = 0; i < states; ++i) {
            mapping.targets[i] = states * labels[i];
        }
        for (unsigned row = 1; row < (1U << states); ++row) {
            unsigned bit = std::countr_zero(row);
            mapping.row_map[row] = mapping.row_map[row & (row - 1)] | (1U << labels[bit]);
        }
        relabelings.push_back(mapping);
    } while (std::next_permutation(labels.begin() + 1, labels.begin() + states));
    return relabelings;
}

struct Exponents {
    int short_prefix;
    int long_prefix;
    int short_suffix;
    int long_suffix;
};

Exponents witness(int easy_states) {
    const int short_prefix = (easy_states - 1) * (easy_states - 1);
    const int period = lcm_prefix(short_prefix + 1);
    const int short_suffix = transient_bound(short_prefix + 1);
    return {short_prefix, short_prefix + period, short_suffix, short_suffix + period};
}

struct Directions {
    bool first_only = false;
    bool second_only = false;
};

Directions check_separator(const Rows& zero, const Exponents& lengths, int states) {
    const unsigned a = power(zero, lengths.short_prefix, states)[0];
    const unsigned b = power(zero, lengths.long_prefix, states)[0];
    const Rows after_first = power(zero, lengths.long_suffix, states);
    const Rows after_second = power(zero, lengths.short_suffix, states);
    Directions directions;
    // An arbitrary one-transition relation can be reduced to one edge of an
    // accepting run. That edge (p,q) accepts exactly the finals in row q of
    // the suffix relation, provided p is reachable from the initial state.
    for (int p = 0; p < states; ++p) {
        for (int q = 0; q < states; ++q) {
            const unsigned ends_first = a & (1U << p) ? after_first[q] : 0;
            const unsigned ends_second = b & (1U << p) ? after_second[q] : 0;
            directions.first_only |= (ends_first & ~ends_second) != 0;
            directions.second_only |= (ends_second & ~ends_first) != 0;
        }
    }
    return directions;
}

void census(int states) {
    const unsigned size = 1U << (states * states);
    std::vector<std::uint8_t> visited(size, 0);
    const auto relabelings = rooted_permutations(states);
    const unsigned row_mask = (1U << states) - 1;
    std::size_t labeled = 0;
    std::size_t orbits = 0;
    Directions easy_two, easy_three;
    for (unsigned code = 0; code < size; ++code) {
        if (visited[code]) {
            continue;
        }
        ++orbits;
        Rows zero{};
        for (int i = 0; i < states; ++i) {
            zero[i] = (code >> (i * states)) & row_mask;
        }
        for (const auto& mapping : relabelings) {
            unsigned relabeled = 0;
            for (int i = 0; i < states; ++i) {
                relabeled |= mapping.row_map[zero[i]] << mapping.targets[i];
            }
            if (!visited[relabeled]) {
                visited[relabeled] = 1;
                ++labeled;
            }
        }
        if (states >= 2) {
            const int t = transient_bound(states);
            if (power(zero, t, states) != power(zero, t + lcm_prefix(states), states)) {
                throw std::logic_error("Boolean power threshold failed");
            }
        }
        if (states <= 3) {
            const Directions result = check_separator(zero, witness(2), states);
            easy_two.first_only |= result.first_only;
            easy_two.second_only |= result.second_only;
        }
        const Directions result = check_separator(zero, witness(3), states);
        easy_three.first_only |= result.first_only;
        easy_three.second_only |= result.second_only;
    }
    if (labeled != size) {
        throw std::logic_error("incomplete enumeration");
    }
    if (states <= 3 && (easy_two.first_only != (states == 3)
                       || easy_two.second_only != (states >= 2))) {
        throw std::logic_error("unexpected six-letter witness classification");
    }
    if (easy_three.first_only || easy_three.second_only != (states >= 3)) {
        throw std::logic_error("unexpected 82-letter witness classification");
    }
    std::cout << states << '\t' << labeled << '\t' << orbits << '\t';
    if (states <= 3) {
        std::cout << easy_two.first_only << '\t' << easy_two.second_only;
    } else {
        std::cout << "-\t-";
    }
    std::cout << '\t' << easy_three.first_only << '\t' << easy_three.second_only << '\n';
}

int main() {
    std::cout << "states\tlabeled_zero_relations\trooted_orbits\t"
                 "six_u_only\tsix_v_only\teighty_two_u_only\teighty_two_v_only\n";
    for (int states = 1; states <= 5; ++states) {
        census(states);
    }
}
