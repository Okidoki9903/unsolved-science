#include <gmpxx.h>

#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

// Search the full blocks of OEIS A001292. For each m, rotate the tokens
// 1,...,m, treating a whole decimal token as a single unit of rotation.
struct Block {
    std::string decimal;
    std::vector<std::size_t> offsets;

    explicit Block(unsigned m) {
        offsets.reserve(m + 1);
        for (unsigned token = 1; token <= m; ++token) {
            offsets.push_back(decimal.size());
            decimal += std::to_string(token);
        }
        offsets.push_back(decimal.size());
    }
};

void check_power_predicate() {
    const mpz_class base("987654321012345678901234567890123456789");
    for (unsigned exponent : {2, 3, 5, 47}) {
        mpz_class power;
        mpz_pow_ui(power.get_mpz_t(), base.get_mpz_t(), exponent);
        if (!mpz_perfect_power_p(power.get_mpz_t())) {
            throw std::logic_error("perfect-power predicate rejected a known power");
        }
    }
    const mpz_class non_power(12);
    if (mpz_perfect_power_p(non_power.get_mpz_t())) {
        throw std::logic_error("perfect-power predicate accepted 12");
    }
}

unsigned block_number(const std::string& input) {
    std::size_t consumed = 0;
    const auto value = std::stoul(input, &consumed);
    if (consumed != input.size() || value < 2 || value > 10000) {
        throw std::invalid_argument("block numbers must be integers from 2 to 10000");
    }
    return static_cast<unsigned>(value);
}

int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::invalid_argument("usage: kashihara-search MIN_M MAX_M");
        const auto first = block_number(argv[1]);
        const auto limit = block_number(argv[2]);
        if (first > limit) throw std::invalid_argument("MIN_M must not exceed MAX_M");
        check_power_predicate();
        std::uint64_t total = 0;
        std::uint64_t found = 0;
        for (unsigned m = first; m <= limit; ++m) {
            const Block block(m);
            mpz_class value(block.decimal, 10);
            mpz_class cyclic_modulus;
            mpz_ui_pow_ui(cyclic_modulus.get_mpz_t(), 10, block.decimal.size());
            --cyclic_modulus;
            for (unsigned i = 0; i < m; ++i) {
                // Compare the arithmetic transition with a separately built string
                // over the first 10,010 nontrivial entries.
                if (m <= 141) {
                    const auto boundary = block.offsets[i];
                    const mpz_class direct(
                        block.decimal.substr(boundary) + block.decimal.substr(0, boundary), 10);
                    if (value != direct) throw std::logic_error("rotation mismatch");
                }
                ++total;
                if (mpz_perfect_power_p(value.get_mpz_t())) {
                    ++found;
                    std::cout << "power block=" << m << " first_token=" << i + 1
                              << " value=" << value.get_str() << '\n';
                }
                unsigned long scale = 1;
                for (auto k = block.offsets[i]; k < block.offsets[i + 1]; ++k) scale *= 10;
                // Move the leading token i+1 to the end of the current number.
                mpz_mul_ui(value.get_mpz_t(), value.get_mpz_t(), scale);
                mpz_submul_ui(value.get_mpz_t(), cyclic_modulus.get_mpz_t(), i + 1);
            }
            if (value != mpz_class(block.decimal, 10)) {
                throw std::logic_error("incomplete rotation cycle");
            }
        }
        const auto last_index = static_cast<std::uint64_t>(limit) * (limit + 1) / 2;
        const auto preceding = std::uint64_t(first - 1) * first / 2;
        if (total != last_index - preceding) throw std::logic_error("incomplete block coverage");
        std::cout << "min_m=" << first << " max_m=" << limit << " last_index=" << last_index
                  << " tested=" << total << " perfect_powers=" << found
                  << " gmp=" << gmp_version << '\n';
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
