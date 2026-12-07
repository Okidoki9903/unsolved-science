// Independent certificate for the strict three-replacement Lonely Runner census.
// Compile with c++ -O3 -std=c++17 independent.cpp -o independent.
// A speed fails at t=a/b exactly when N*min(av mod b, -av mod b) <= b.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>
using Triple = std::array<int, 3>;
using Row = std::vector<int>;
using U64 = std::uint64_t;

bool fails(int n, int a, int b, int v) {
    int r = a * v % b;
    return n * std::min(r, b - r) <= b;
}
bool has(const Row &members, int x) {
    return std::binary_search(members.begin(), members.end(), x);
}

// For each d collect all rational clocks whose *only* failing original speed is d.
// One success among three deleted speeds is then a valid witness for that whole
// deletion triple. Include only the high speeds which would spoil each clock.
std::vector<std::vector<Row>> solo_clocks(int n) {
    std::vector<std::vector<Row>> clocks(n);
    for (int b = 2; b <= 4 * n; ++b)
        for (int a = 1; 2 * a <= b; ++a) {
            if (std::gcd(a, b) != 1)
                continue;
            int blocker = 0;
            for (int v = 1; v < n; ++v)
                if (fails(n, a, b, v)) {
                    if (blocker) {
                        blocker = -1;
                        break;
                    }
                    blocker = v;
                }
            if (blocker <= 0)
                continue;
            Row row;
            for (int v = n; v <= 8 * n; ++v)
                if (fails(n, a, b, v))
                    row.push_back(v);
            clocks[blocker].push_back(row);
        }
    for (auto &rows : clocks) {
        std::sort(rows.begin(), rows.end(), [](const Row &a, const Row &b) {
            return a.size() != b.size() ? a.size() < b.size() : a < b;
        });
        rows.erase(std::unique(rows.begin(), rows.end()), rows.end());
    }
    return clocks;
}

U64 triple_key(Triple t, int base) {
    std::sort(t.begin(), t.end());
    return (U64(t[0]) * base + t[1]) * base + t[2];
}

// Direct elementary enumeration: take one speed in the first blocked set,
// a second in its first still-unhit set (or any speed if none remains), and a
// third in the common intersection of all unhit sets. Distinct paths may give
// the same unordered triple; deduplicate before combining the different d.
std::vector<U64> possible_highs(int n, const std::vector<Row> &rows) {
    Row speeds(7 * n + 1);
    std::iota(speeds.begin(), speeds.end(), n);
    std::vector<U64> result;
    const Row &first = rows.empty() ? speeds : rows.front();
    for (int a : first) {
        std::vector<const Row *> any_left;
        for (const auto &row : rows)
            if (!has(row, a))
                any_left.push_back(&row);
        const Row &second = any_left.empty() ? speeds : *any_left.front();
        for (int b : second) {
            if (a == b)
                continue;
            std::vector<const Row *> left;
            for (auto row : any_left)
                if (!has(*row, b))
                    left.push_back(row);
            const Row &third = left.empty() ? speeds : *left.front();
            for (int c : third) {
                if (c == a || c == b)
                    continue;
                if (std::all_of(left.begin(), left.end(),
                                [&](const Row *row) { return has(*row, c); }))
                    result.push_back(triple_key({a, b, c}, 8 * n + 1));
            }
        }
    }
    std::sort(result.begin(), result.end());
    result.erase(std::unique(result.begin(), result.end()), result.end());
    return result;
}

bool exact_clock(int n, Triple removed, Triple added) {
    Row speeds;
    for (int i = 1; i < n; i++)
        if (std::find(removed.begin(), removed.end(), i) == removed.end())
            speeds.push_back(i);
    speeds.insert(speeds.end(), added.begin(), added.end());
    for (int b = 2; b <= 16 * n; b++)
        for (int a = 1; 2 * a <= b; ++a) {
            if (std::all_of(speeds.begin(), speeds.end(),
                            [&](int v) { return !fails(n, a, b, v); }))
                return true;
        }
    return false;
}

U64 choose3(U64 a) { return a * (a - 1) * (a - 2) / 6; }
U64 scan(int n) {
    int base = 8 * n + 1;
    auto rows = solo_clocks(n);
    // Sorting by high triple reunites precisely the inadequate single deletions.
    std::vector<U64> keys;
    for (int d = 1; d < n; d++)
        for (U64 key : possible_highs(n, rows[d]))
            keys.push_back(key * n + d);
    std::sort(keys.begin(), keys.end());
    U64 remaining = 0;
    for (size_t i = 0; i < keys.size();) {
        size_t j = i + 1;
        U64 key = keys[i] / n;
        while (j < keys.size() && keys[j] / n == key)
            ++j;
        if (j - i >= 3) {
            Triple added = {int(key / base / base), int(key / base % base), int(key % base)};
            for (size_t a = i; a < j; a++)
                for (size_t b = a + 1; b < j; b++)
                    for (size_t c = b + 1; c < j; c++) {
                        Triple del = {int(keys[a] % n), int(keys[b] % n), int(keys[c] % n)};
                        if (!exact_clock(n, del, added))
                            throw std::runtime_error("no strict witness");
                        ++remaining;
                    }
        }
        i = j;
    }
    std::cout << n << " " << keys.size() << " " << remaining << " "
              << choose3(n - 1) * choose3(7 * n + 1) << "\n"
              << std::flush;
    return remaining;
}

int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    int lo = std::stoi(argv[1]), hi = std::stoi(argv[2]);
    if (lo < 8 || hi > 200 || lo > hi)
        return 2;
    for (int n = lo; n <= hi; ++n)
        scan(n);
}
