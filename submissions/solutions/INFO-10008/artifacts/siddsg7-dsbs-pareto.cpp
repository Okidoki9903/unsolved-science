// Exact deterministic Pareto frontier for short binary distributed codes.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <vector>

constexpr unsigned max_alphabet = 16;
constexpr unsigned max_moments = 9;
using Encoder = std::array<unsigned char, max_alphabet>;
using Moments = std::array<int, max_moments>;
using Rows = std::array<std::array<Moments, 2>, max_alphabet>;

struct Point {
    int y = std::numeric_limits<int>::max();
    Encoder encoder_x{};
    unsigned encoder_y_mask = 0;
};

unsigned power(unsigned base, unsigned exponent) {
    unsigned result = 1;
    for (unsigned i = 0; i < exponent; ++i) result *= base;
    return result;
}

void restricted_growth(unsigned place, unsigned used, unsigned alphabet, unsigned limit, Encoder& map,
                       std::vector<Encoder>& output) {
    if (place == alphabet) {
        output.push_back(map);
        return;
    }
    for (unsigned label = 0; label < std::min(used + 1, limit); ++label) {
        map[place] = static_cast<unsigned char>(label);
        restricted_growth(place + 1, std::max(used, label + 1), alphabet, limit, map, output);
    }
}

std::vector<Encoder> binary_orbits(unsigned n) {
    const unsigned alphabet = 1u << n;
    const unsigned map_count = 1u << alphabet;
    std::vector<std::array<unsigned, max_alphabet>> transforms;
    std::vector<unsigned> order(n);
    std::iota(order.begin(), order.end(), 0u);
    do {
        for (unsigned translated = 0; translated < alphabet; ++translated) {
            std::array<unsigned, max_alphabet> transformed{};
            for (unsigned x = 0; x < alphabet; ++x) {
                unsigned image = 0;
                for (unsigned i = 0; i < n; ++i) image |= ((x >> i) & 1u) << order[i];
                transformed[x] = image ^ translated;
            }
            transforms.push_back(transformed);
        }
    } while (std::next_permutation(order.begin(), order.end()));

    std::vector<bool> visited(map_count, false);
    std::vector<Encoder> representatives;
    for (unsigned mask = 0; mask < map_count; mask += 2) {
        if (visited[mask]) continue;
        Encoder map{};
        for (unsigned x = 0; x < alphabet; ++x) map[x] = static_cast<unsigned char>((mask >> x) & 1u);
        representatives.push_back(map);
        for (const auto& perm : transforms) {
            unsigned transformed = 0;
            for (unsigned x = 0; x < alphabet; ++x) transformed |= (map[perm[x]] ^ map[perm[0]]) << x;
            visited[transformed] = true;
        }
    }
    return representatives;
}

std::vector<Rows> prepare_y(unsigned n, unsigned numerator, unsigned denominator) {
    const unsigned alphabet = 1u << n;
    std::array<int, max_alphabet> weights{};
    for (unsigned xor_value = 0; xor_value < alphabet; ++xor_value) {
        const unsigned distance = std::popcount(xor_value);
        weights[xor_value] = static_cast<int>(power(numerator, distance) * power(denominator - numerator, n - distance));
    }
    std::vector<Rows> prepared(1u << (alphabet - 1));
    for (unsigned index = 0; index < prepared.size(); ++index) {
        const unsigned mask = 2 * index;
        for (unsigned x = 0; x < alphabet; ++x) {
            for (unsigned y = 0; y < alphabet; ++y) {
                auto& row = prepared[index][x][(mask >> y) & 1u];
                const int w = weights[x ^ y];
                row[0] += w;
                for (unsigned bit = 0; bit < n; ++bit) {
                    if ((x >> bit) & 1u) row[1 + bit] += w;
                    if ((y >> bit) & 1u) row[1 + n + bit] += w;
                }
            }
        }
    }
    return prepared;
}

std::array<int, 2> optimal_losses(unsigned n, unsigned messages_x, const Encoder& map, const Rows& y) {
    std::array<std::array<Moments, 2>, 4> cells{};
    for (unsigned x = 0; x < (1u << n); ++x) {
        for (unsigned b = 0; b < 2; ++b) {
            auto& cell = cells[map[x]][b];
            for (unsigned k = 0; k < 1 + 2 * n; ++k) cell[k] += y[x][b][k];
        }
    }
    std::array<int, 2> loss{};
    for (unsigned a = 0; a < messages_x; ++a) {
        for (const auto& cell : cells[a]) {
            for (unsigned bit = 0; bit < n; ++bit) {
                loss[0] += std::min(cell[1 + bit], cell[0] - cell[1 + bit]);
                loss[1] += std::min(cell[1 + n + bit], cell[0] - cell[1 + n + bit]);
            }
        }
    }
    return loss;
}

std::string x_truth(unsigned n, const Encoder& map) {
    std::string truth;
    for (unsigned x = 0; x < (1u << n); ++x) truth += static_cast<char>('0' + map[x]);
    return truth;
}

std::string y_truth(unsigned n, unsigned mask) {
    std::string truth;
    for (unsigned y = 0; y < (1u << n); ++y) truth += static_cast<char>('0' + ((mask >> y) & 1u));
    return truth;
}

void frontier(unsigned n, unsigned messages_x, unsigned numerator, unsigned denominator,
              const std::vector<Encoder>& encoders_x) {
    const auto encoders_y = prepare_y(n, numerator, denominator);
    const unsigned weight_denominator = (1u << n) * power(denominator, n);
    std::vector<Point> best(n * weight_denominator + 1);
    for (const auto& x : encoders_x) {
        for (unsigned index = 0; index < encoders_y.size(); ++index) {
            const auto [loss_x, loss_y] = optimal_losses(n, messages_x, x, encoders_y[index]);
            auto& point = best[static_cast<unsigned>(loss_x)];
            if (loss_y < point.y) point = {loss_y, x, 2 * index};
        }
    }
    int lowest_y = std::numeric_limits<int>::max();
    for (unsigned i = 0; i < best.size(); ++i) {
        const auto& point = best[i];
        if (point.y >= lowest_y) continue;
        lowest_y = point.y;
        std::cout << n << ',' << messages_x << ',' << numerator << ',' << denominator << ','
                  << encoders_x.size() << ',' << encoders_y.size() << ',' << n * weight_denominator << ','
                  << i << ',' << point.y << ',' << x_truth(n, point.encoder_x) << ','
                  << y_truth(n, point.encoder_y_mask) << '\n';
    }
}

int main() {
    std::cout << "block_bits,x_messages,flip_num,flip_den,x_representatives,y_representatives,"
                 "distortion_denominator,x_num,y_num,x_truth_table,y_truth_table\n";
    Encoder empty{};
    std::vector<Encoder> four_messages_three_bits;
    restricted_growth(0, 0, 8, 4, empty, four_messages_three_bits);
    const auto two_messages_four_bits = binary_orbits(4);
    constexpr std::array<std::array<unsigned, 2>, 6> probabilities{{{0, 1}, {1, 10}, {1, 4}, {1, 3}, {2, 5}, {1, 2}}};
    for (const auto [numerator, denominator] : probabilities) {
        frontier(3, 4, numerator, denominator, four_messages_three_bits);
        frontier(4, 2, numerator, denominator, two_messages_four_bits);
    }
}
