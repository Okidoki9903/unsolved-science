#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <exception>
#include <iostream>
#include <limits>
#include <random>
#include <string>
#include <utility>
#include <vector>

// The saved witness is the certificate. This optional search reconstructs it
// with GCC/libstdc++ on the recorded seeds. It covers words of length <=192.
using Limbs = std::array<std::uint64_t, 3>;

struct Word {
    Limbs data{};
    bool bit(int i) const { return (data[i / 64] >> (i % 64)) & 1; }
    void flip(int i) { data[i / 64] ^= std::uint64_t{1} << (i % 64); }
};

struct Score {
    int cost = 0;
    int peak = 0;
};

void shift_one(Limbs& x) {
    x = {(x[0] >> 1) | (x[1] << 63), (x[1] >> 1) | (x[2] << 63), x[2] >> 1};
}

Score evaluate(const Word& a, const Word& mask, int length, int target) {
    Limbs b;
    for (int i = 0; i < 3; ++i) b[i] = mask.data[i] ^ a.data[i];
    Score result;
    for (int whole = 0; whole < 3; ++whole) {
        Limbs shifted_a{}, shifted_b{};
        for (int i = 0; i + whole < 3; ++i) {
            shifted_a[i] = a.data[i + whole];
            shifted_b[i] = b[i + whole];
        }
        // At later shifts, the overlap interval itself has at most target cells.
        for (int r = 0; r < 64 && 64 * whole + r < length - target; ++r) {
            if (whole || r) {
                int forward = 0, backward = 0;
                for (int j = 0; j + whole < 3; ++j) {
                    forward += std::popcount(shifted_a[j] & b[j]);
                    backward += std::popcount(shifted_b[j] & a.data[j]);
                }
                for (int count : {forward, backward}) {
                    result.peak = std::max(result.peak, count);
                    if (count >= target) {
                        int excess = count - target;
                        result.cost += 1 + excess * (8 + 7 * excess);
                    }
                }
            }
            shift_one(shifted_a);
            shift_one(shifted_b);
        }
    }
    return result;
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "usage: search n target restarts seed\n";
        return 2;
    }
    int n, target, restarts, seed;
    try {
        n = std::stoi(argv[1]); target = std::stoi(argv[2]);
        restarts = std::stoi(argv[3]); seed = std::stoi(argv[4]);
    } catch (const std::exception&) {
        return 2;
    }
    if (n < 1 || n > 96 || target < 1 || target > n || restarts < 1) return 2;
    const int length = 2 * n;
    Word mask, best_word;
    for (int i = 0; i < length; ++i) mask.flip(i);
    std::mt19937 rng(seed);
    std::uniform_real_distribution<double> uniform(0, 1);
    int best_cost = std::numeric_limits<int>::max();
    for (int trial = 0; trial < restarts; ++trial) {
        std::vector<std::pair<double, int>> priorities;
        for (int i = 0; i < length; ++i) {
            double from_end = std::min(i + .5, length - i - .5) / n;
            double bias = from_end < .23 ? .02 : (from_end < .6 ? .46 : .82);
            priorities.emplace_back(uniform(rng) - bias, i);
        }
        std::sort(priorities.begin(), priorities.end());
        Word current;
        for (int i = 0; i < n; ++i) current.flip(priorities[i].second);
        if (trial % 5) current = best_word;
        Score score = evaluate(current, mask, length, target);
        constexpr int steps = 120000;
        for (int step = 0; step < steps; ++step) {
            int i = rng() % length;
            int j = rng() % length;
            Word proposed = current;
            if (rng() % 12 == 0) {
                int width = 2 + rng() % 12;
                if (i > j) std::swap(i, j);
                for (int k = 0; k < std::min(width, (j - i + 1) / 2); ++k) {
                    if (current.bit(i + k) != current.bit(j - k)) {
                        proposed.flip(i + k); proposed.flip(j - k);
                    }
                }
            } else {
                if (current.bit(i) == current.bit(j)) continue;
                proposed.flip(i); proposed.flip(j);
            }
            Score next = evaluate(proposed, mask, length, target);
            double cooling = 1.0 - static_cast<double>(step) / steps;
            double temperature = .4 + (trial % 5 ? 2.6 : 11.) * cooling * cooling;
            if (next.cost <= score.cost || uniform(rng) < std::exp((score.cost - next.cost) / temperature)) {
                current = proposed;
                score = next;
            }
            if (score.cost < best_cost) {
                best_cost = score.cost;
                best_word = current;
            }
            if (score.peak <= target) {
                for (int q = 0; q < length; ++q) std::cout << current.bit(q);
                std::cout << '\n';
                return 0;
            }
        }
    }
    return 1;
}
