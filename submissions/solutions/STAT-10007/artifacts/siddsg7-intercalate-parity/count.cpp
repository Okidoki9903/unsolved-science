#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>

using Count = std::uint64_t;
constexpr int MAX_ORDER = 8;
using Permutation = std::array<int, MAX_ORDER>;
using Key = std::array<int, 4>;

struct Cycles {
    std::array<Permutation, MAX_ORDER> members{};
    Permutation sizes{};
    int count = 0;
};

Cycles decompose(const Permutation& p, int n) {
    Cycles result;
    unsigned remaining = (1U << n) - 1;
    while (remaining) {
        int first = __builtin_ctz(remaining);
        int x = first;
        int length = 0;
        do {
            result.members[result.count][length++] = x;
            remaining ^= 1U << x;
            x = p[x];
        } while (x != first);
        result.sizes[result.count++] = length;
    }
    return result;
}

bool is_odd(const Permutation& p, int n) {
    unsigned remaining = (1U << n) - 1;
    int count = 0;
    while (remaining) {
        int start = __builtin_ctz(remaining);
        int x = start;
        do {
            remaining ^= 1U << x;
            x = p[x];
        } while (x != start);
        ++count;
    }
    return (n - count) % 2;
}

struct Square {
    int n;
    std::array<Permutation, MAX_ORDER> row{}, inverse_row{}, inverse_col{};

    Square(const std::string& line, int order) : n(order) {
        int next = 0;
        std::array<unsigned, MAX_ORDER> row_used{}, col_used{};
        for (char c : line) {
            if (c == ' ' || c == '\r' || c == '\t') continue;
            int value = c - '0';
            if (next >= n * n || value < 0 || value >= n)
                throw std::runtime_error("malformed square");
            int r = next / n, j = next % n;
            unsigned bit = 1U << value;
            if ((row_used[r] | col_used[j]) & bit) throw std::runtime_error("repeated symbol");
            row_used[r] |= bit;
            col_used[j] |= bit;
            row[r][j] = value;
            inverse_row[r][value] = j;
            inverse_col[j][value] = r;
            ++next;
        }
        if (next != n * n) throw std::runtime_error("incomplete square");
        for (int i = 0; i < n; ++i)
            if (row[0][i] != i || row[i][0] != i)
                throw std::runtime_error("expected a reduced square");
    }

    Permutation relative(int first, int second) const {
        Permutation result{};
        for (int s = 0; s < n; ++s) result[s] = row[second][inverse_row[first][s]];
        return result;
    }

    Key statistics() const {
        Key summary{};
        for (int r = 0; r < n; ++r) {
            for (int u = r + 1; u < n; ++u) {
                for (int c = 0; c < n; ++c) {
                    int d = inverse_row[u][row[r][c]];
                    summary[0] += d > c && row[r][d] == row[u][c];
                }
            }
            Permutation symbol{};
            for (int i = 0; i < n; ++i) symbol[i] = inverse_row[i][r];
            summary[1] += is_odd(row[r], n);
            summary[2] += is_odd(inverse_col[r], n);
            summary[3] += is_odd(symbol, n);
        }
        assert((summary[1] + summary[2] + summary[3]) % 2 == (n * (n - 1) / 2) % 2);
        return summary;
    }

    bool extends(int first, int second, int first_image, const Permutation& symbols) const {
        Permutation columns{};
        for (int c = 0; c < n; ++c)
            columns[c] = inverse_row[first_image][symbols[row[first][c]]];
        for (int r = 0; r < n; ++r) {
            if (r == first || r == second) continue;
            int rr = inverse_col[columns[0]][symbols[r]];
            for (int c = 1; c < n; ++c)
                if (row[rr][columns[c]] != symbols[row[r][c]]) return false;
        }
        return true;
    }

    int conjugators(const Cycles& from, const Cycles& to, int first, int second,
                    int first_image, Permutation& mapping, int depth, unsigned used) const {
        if (depth == from.count) return extends(first, second, first_image, mapping);
        int length = from.sizes[depth];
        int total = 0;
        for (int j = 0; j < to.count; ++j) {
            if ((used & (1U << j)) || to.sizes[j] != length) continue;
            for (int rotation = 0; rotation < length; ++rotation) {
                for (int i = 0; i < length; ++i)
                    mapping[from.members[depth][i]] = to.members[j][(i + rotation) % length];
                total += conjugators(from, to, first, second, first_image, mapping, depth + 1,
                                     used | (1U << j));
            }
        }
        return total;
    }

    int autotopisms() const {
        std::array<Permutation, MAX_ORDER> edge_type{};
        std::array<std::uint32_t, MAX_ORDER> signature{};
        std::map<unsigned, int> type_ids;
        Permutation centralizer{};
        for (int a = 0; a < n; ++a) {
            for (int b = a + 1; b < n; ++b) {
                Cycles cycles = decompose(relative(a, b), n);
                unsigned key = 0;
                Permutation repeats{};
                int size = 1;
                for (int i = 0; i < cycles.count; ++i) {
                    int length = cycles.sizes[i];
                    assert(length >= 2);
                    key += 1U << (3 * (length - 2));
                    size *= length * ++repeats[length - 1];
                }
                int id = type_ids.emplace(key, static_cast<int>(type_ids.size())).first->second;
                assert(id < MAX_ORDER);
                edge_type[a][b] = edge_type[b][a] = id;
                centralizer[id] = size;
                signature[a] += 1U << (4 * id);
                signature[b] += 1U << (4 * id);
            }
        }
        int first = 0;
        int best_class = n + 1;
        for (int a = 0; a < n; ++a) {
            int same = std::count(signature.begin(), signature.begin() + n, signature[a]);
            if (same < best_class) {
                first = a;
                best_class = same;
            }
        }
        int second = first == 0 ? 1 : 0;
        for (int b = 0; b < n; ++b)
            if (b != first && centralizer[edge_type[first][b]] <
                                  centralizer[edge_type[first][second]]) second = b;

        Cycles from = decompose(relative(first, second), n);
        int total = 0;
        for (int a = 0; a < n; ++a) {
            if (signature[a] != signature[first]) continue;
            for (int b = 0; b < n; ++b) {
                if (b == a || signature[b] != signature[second] ||
                    edge_type[a][b] != edge_type[first][second]) continue;
                Cycles to = decompose(relative(a, b), n);
                Permutation mapping{};
                total += conjugators(from, to, first, second, a, mapping, 0, 0);
            }
        }
        assert(total >= 1);
        return total;
    }
};

Count factorial(int n) {
    Count result = 1;
    for (int i = 2; i <= n; ++i) result *= i;
    return result;
}

int main(int argc, char** argv) {
    if (argc != 3 || (std::string(argv[2]) != "reduced" && std::string(argv[2]) != "isotopy")) {
        std::cerr << "usage: count ORDER reduced|isotopy < squares.txt\n";
        return 1;
    }
    int n = std::stoi(argv[1]);
    if (n < 3 || n > MAX_ORDER) return 1;
    bool isotopy = std::string(argv[2]) == "isotopy";
    Count orbit_numerator = n * factorial(n);
    Count scanned = 0;
    std::map<int, Count> automorphism_histogram;
    std::map<Key, Count> histogram;
    std::ios::sync_with_stdio(false);
    for (std::string line; std::getline(std::cin, line);) {
        Square square(line, n);
        int automorphisms = isotopy ? square.autotopisms() : 1;
        if (isotopy) ++automorphism_histogram[automorphisms];
        assert(orbit_numerator % automorphisms == 0);
        histogram[square.statistics()] += isotopy ? orbit_numerator / automorphisms : 1;
        ++scanned;
    }
    std::cerr << "scanned " << scanned << " squares";
    for (auto [size, count] : automorphism_histogram) std::cerr << ' ' << size << ':' << count;
    std::cerr << '\n';
    std::cout << "intercalates,odd_rows,odd_columns,odd_symbols,reduced_count\n";
    for (const auto& [key, count] : histogram)
        std::cout << key[0] << ',' << key[1] << ',' << key[2] << ',' << key[3] << ',' << count << '\n';
}
