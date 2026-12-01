// Exhaustive test of every set, at mediants between consecutive equality breakpoints.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
struct Rational {
    int a, b;
    bool operator<(Rational y) const { return int64_t(a) * y.b < int64_t(y.a) * b; }
};
int main() {
    for (int n = 8; n <= 12; n++) {
        int maximum = 8 * n;
        std::set<Rational> changes = {{0, 1}, {1, 2}};
        for (int v = 1; v <= maximum; v++)
            for (int k = 0; k <= v; k++)
                for (int sign : {-1, 1}) {
                    int a = n * k + sign, b = n * v;
                    if (a <= 0 || 2 * a >= b)
                        continue;
                    int g = std::gcd(a, b);
                    changes.insert({a / g, b / g});
                }
        std::vector<Rational> times;
        for (auto i = changes.begin(); std::next(i) != changes.end(); ++i) {
            auto j = std::next(i);
            times.push_back({i->a + j->a, i->b + j->b});
        }
        long long count = 0;
        for (int d = 1; d < n; d++)
            for (int e = d + 1; e < n; e++)
                for (int f = e + 1; f < n; f++) {
                    std::vector<Rational> eligible;
                    for (auto [a, b] : times) {
                        bool ok = true;
                        for (int v = 1; v < n; v++)
                            if (v != d && v != e && v != f) {
                                int r = a * v % b;
                                if (n * std::min(r, b - r) <= b) {
                                    ok = false;
                                    break;
                                }
                            }
                        if (ok)
                            eligible.push_back({a, b});
                    }
                    int W = (int(eligible.size()) + 63) / 64;
                    std::vector<std::vector<std::uint64_t>> available(
                        maximum + 1, std::vector<std::uint64_t>(W));
                    for (int v = n; v <= maximum; v++)
                        for (size_t j = 0; j < eligible.size(); j++) {
                            auto [a, b] = eligible[j];
                            int r = a * v % b;
                            if (n * std::min(r, b - r) > b)
                                available[v][j / 64] |= std::uint64_t(1) << (j % 64);
                        }
                    for (int a = n; a <= maximum; a++)
                        for (int b = a + 1; b <= maximum; b++)
                            for (int c = b + 1; c <= maximum; c++) {
                                bool found = false;
                                for (int k = 0; k < W; k++)
                                    if (available[a][k] & available[b][k] & available[c][k]) {
                                        found = true;
                                        break;
                                    }
                                if (!found) {
                                    std::cerr << "Missing witness at n=" << n << "\n";
                                    return 1;
                                }
                                ++count;
                            }
                }
        std::cout << n << " literal speed sets checked: " << count << "\n";
    }
}
