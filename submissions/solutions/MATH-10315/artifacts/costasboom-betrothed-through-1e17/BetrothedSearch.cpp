#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using u128 = unsigned __int128;

constexpr u64 max_bound = 100'000'000'000'000'000;

u64 integer_sqrt(u64 n) {
    if (n == 0) return 0;
    auto r = static_cast<u64>(std::sqrt(static_cast<long double>(n)));
    while (r + 1 <= n / (r + 1)) ++r;
    while (r > n / r) --r;
    return r;
}

std::vector<u32> primes_through(u64 limit) {
    std::vector<bool> composite(limit + 1);
    std::vector<u32> primes;
    for (u64 p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        primes.push_back(static_cast<u32>(p));
        for (u64 m = p * p; m <= limit; m += p) composite[m] = true;
    }
    return primes;
}

// A factor p^e of the root contributes 1 + p + ... + p^(2e) to sigma(root^2).
u64 prime_power_sum(u64 p, unsigned exponent) {
    u64 power = 1;
    u64 sum = 1;
    for (unsigned i = 0; i < exponent; ++i) {
        power *= p;
        sum += power;
    }
    return sum;
}

u128 partner_sigma(u64 root, bool doubled, const std::vector<u32>& primes) {
    u128 sum = 1;
    if (doubled) {
        unsigned exponent = 1;
        while (root % 2 == 0) {
            root /= 2;
            exponent += 2;
        }
        sum = prime_power_sum(2, exponent);
    }
    for (u64 p : primes) {
        if (p > root / p) break;
        unsigned exponent = 0;
        while (root % p == 0) {
            root /= p;
            exponent += 2;
        }
        if (exponent != 0) sum *= prime_power_sum(p, exponent);
    }
    if (root > 1) sum *= prime_power_sum(root, 2);
    return sum;
}

struct Counts {
    u64 scanned = 0;
    u64 candidate_pairs = 0;
    u64 solutions = 0;
};

void check(u64 n, u64 sigma, const std::vector<u32>& primes, Counts& counts) {
    ++counts.scanned;
    if (sigma <= 2 * n + 1) return;
    const u64 m = sigma - n - 1;
    if (n % 2 != m % 2) throw std::logic_error("unexpected divisor-sum parity");
    u64 root = integer_sqrt(m);
    const bool doubled = root * root != m;
    if (doubled) {
        if (m % 2 != 0) return;
        root = integer_sqrt(m / 2);
        if (2 * root * root != m) return;
    }
    ++counts.candidate_pairs;
    const auto sigma_m = partner_sigma(root, doubled, primes);
    std::cout << "candidate " << n << ' ' << m << '\n';
    if (sigma_m != sigma) return;
    ++counts.solutions;
    std::cout << "pair " << n << ' ' << m << '\n';
}

Counts search(u64 bound) {
    constexpr u64 block_size = 1 << 20;
    const u64 last = integer_sqrt(bound);
    // sigma(n) <= n H_n < 41n on this domain. This prime list is sufficient
    // to factor the square root of either candidate, including partners > bound.
    const auto primes = primes_through(integer_sqrt(integer_sqrt(41 * bound)));
    std::vector<u32> remaining(block_size);
    std::vector<u64> odd_sigma(block_size);
    std::vector<unsigned> twos(block_size);
    Counts counts;
    for (u64 first = 1; first <= last; first += block_size) {
        const u64 end = std::min(first + block_size, last + 1);
        for (u64 r = first; r < end; ++r) {
            auto odd = r;
            unsigned exponent = 0;
            while (odd % 2 == 0) {
                odd /= 2;
                ++exponent;
            }
            remaining[r - first] = static_cast<u32>(odd);
            odd_sigma[r - first] = 1;
            twos[r - first] = exponent;
        }
        for (u64 p : primes) {
            if (p == 2) continue;
            if (p * p >= end) break;
            const u64 start = ((first + p - 1) / p) * p;
            for (u64 r = start; r < end; r += p) {
                auto& rest = remaining[r - first];
                unsigned exponent = 0;
                while (rest % p == 0) {
                    rest /= static_cast<u32>(p);
                    exponent += 2;
                }
                odd_sigma[r - first] *= prime_power_sum(p, exponent);
            }
        }
        for (u64 r = first; r < end; ++r) {
            const u64 i = r - first;
            const u64 rest = remaining[i];
            const u64 odd = odd_sigma[i] * (rest == 1 ? 1 : prime_power_sum(rest, 2));
            const u64 n = r * r;
            if (n > 1) check(n, odd * prime_power_sum(2, 2 * twos[i]), primes, counts);
            if (n <= bound / 2) {
                check(2 * n, odd * prime_power_sum(2, 2 * twos[i] + 1), primes, counts);
            }
        }
    }
    return counts;
}

int main(int argc, char** argv) {
    try {
        if (argc != 2) throw std::invalid_argument("usage: betrothed-search BOUND (4 to 10^17)");
        std::size_t parsed = 0;
        const std::string input = argv[1];
        const u64 bound = std::stoull(input, &parsed);
        if (parsed != input.size() || bound < 4 || bound > max_bound) {
            throw std::invalid_argument("bound must be an integer from 4 to 10^17");
        }
        const auto counts = search(bound);
        const u64 expected = integer_sqrt(bound) - 1 + integer_sqrt(bound / 2);
        if (counts.scanned != expected) throw std::logic_error("incomplete enumeration");
        std::cout << "bound=" << bound << " scanned=" << counts.scanned
                  << " candidate_pairs=" << counts.candidate_pairs
                  << " solutions=" << counts.solutions << '\n';
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
