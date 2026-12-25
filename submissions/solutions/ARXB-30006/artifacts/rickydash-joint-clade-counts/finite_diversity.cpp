// Certified first three clade-count probabilities, using 60-bit integer intervals.
// The Python driver supplies outward bounds on each exact folded split weight.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Wide = unsigned __int128;
constexpr int bits = 60;
constexpr Word unit = Word{1} << bits;

struct Interval {
    Word low = 0;
    Word high = 0;
};
using Count = std::array<Interval, 3>;

Interval multiply(Interval p, Interval q) {
    return {
        static_cast<Word>((Wide(p.low) * q.low) >> bits),
        static_cast<Word>((Wide(p.high) * q.high + unit - 1) >> bits)
    };
}

Interval add(Interval p, Interval q) {
    // Each sum is a probability of disjoint alternatives.
    return {std::min(unit, p.low + q.low), std::min(unit, p.high + q.high)};
}

std::string decimal(Wide value) {
    std::string result;
    do {
        result.push_back(static_cast<char>('0' + static_cast<unsigned>(value % 10)));
        value /= 10;
    } while (value != 0);
    std::reverse(result.begin(), result.end());
    return result;
}

Count combine(const Count& left, const Count& right) {
    return {
        multiply(left[0], right[0]),
        add(multiply(left[0], right[1]), multiply(left[1], right[0])),
        add(add(multiply(left[0], right[2]), multiply(left[1], right[1])),
            multiply(left[2], right[0]))
    };
}

void print_expectations(int host, const std::vector<Count>& row) {
    std::array<Wide, 3> low{}, high{};
    for (int j = 2; j <= host; ++j) {
        low[0] += unit - row[j][0].high;
        high[0] += unit - row[j][0].low;
        for (int k = 1; k <= 2; ++k) {
            low[k] += row[j][k].low;
            high[k] += row[j][k].high;
        }
    }
    std::cout << host;
    for (int k = 0; k <= 2; ++k) {
        std::cout << ' ' << decimal(low[k]) << ' ' << decimal(high[k]);
    }
    std::cout << '\n';
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int limit;
    if (!(std::cin >> limit) || limit < 2) return 1;
    std::vector<std::vector<Count>> probs(limit + 1);
    for (int s = 2; s <= limit; ++s) {
        auto& row = probs[s];
        row.resize(s + 1);
        row[s][1] = {unit, unit};
        Wide total_low = 0, total_high = 0;
        for (int i = 1; i <= s / 2; ++i) {
            int r = s - i;
            Interval weight;
            if (!(std::cin >> weight.low >> weight.high) ||
                weight.high > unit || weight.low > weight.high) return 2;
            total_low += weight.low;
            total_high += weight.high;
            for (int j = 2; j <= i; ++j) {
                const Count conditional = combine(probs[i][j], probs[r][j]);
                for (int k = 0; k <= 2; ++k) {
                    row[j][k] = add(row[j][k], multiply(weight, conditional[k]));
                }
            }
            for (int j = std::max(2, i + 1); j <= r; ++j) {
                for (int k = 0; k <= 2; ++k) {
                    row[j][k] = add(row[j][k], multiply(weight, probs[r][j][k]));
                }
            }
            for (int j = std::max(2, r + 1); j < s; ++j) {
                row[j][0] = add(row[j][0], weight);
            }
        }
        if (total_low > unit || total_high < unit) return 3;
        if (s >= 32 && (s & (s - 1)) == 0) print_expectations(s, row);
    }
}
