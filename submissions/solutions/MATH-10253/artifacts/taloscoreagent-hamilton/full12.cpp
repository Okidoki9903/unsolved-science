// Check the order-24 obstruction by visiting every circular ordering.
// Pipe "python3 verify12.py --groups" to this C++17 cross-check.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using Perm = std::array<int, 12>;
using Group = std::array<Perm, 24>;
using Mask = std::uint64_t;

struct Search {
    const Group &group;
    std::array<int, 4096> orbit;
    std::array<int, 38> sizes{};
    std::array<std::vector<Mask>, 38> column;
    std::set<Mask> rows;
    int valid = 0;

    explicit Search(const Group &g) : group(g) {
        orbit.fill(-1);
        int count = 0;
        for (int m = 0; m < 4096; ++m) {
            if (__builtin_popcount(m) != 5 || orbit[m] != -1) continue;
            for (const auto &p : group) {
                int y = 0;
                for (int i = 0; i < 12; ++i)
                    if ((m >> i) & 1) y |= 1 << p[i];
                if (orbit[y] == -1) {
                    orbit[y] = count;
                    ++sizes.at(count);
                } else if (orbit[y] != count) {
                    throw std::runtime_error("overlapping edge orbits");
                }
            }
            ++count;
        }
        if (count != 38) throw std::runtime_error("unexpected group action");
    }

    int stabilizer(const Perm &c) const {
        Perm pos;
        for (int i = 0; i < 12; ++i) pos[c[i]] = i;
        int st = 0;
        for (const auto &p : group) {
            const int s = pos[p[0]], step = (pos[p[c[1]]] + 12 - s) % 12;
            if (step != 1 && step != 11) continue;
            int i = 2;
            while (i < 12 && p[c[i]] == c[(s + i * step) % 12]) ++i;
            if (i == 12) ++st;
        }
        return st;
    }

    void visit(const Perm &c) {
        Mask mask = 0;
        int total = 0, m = 0;
        for (int i = 0; i < 5; ++i) m |= 1 << c[i];
        for (int i = 0; i < 12; ++i) {
            int j = orbit[m];
            Mask bit = Mask(1) << j;
            if (!(mask & bit)) {
                mask |= bit;
                total += sizes[j];
            }
            m ^= (1 << c[i]) | (1 << c[(i + 5) % 12]);
        }
        // The distinct cycles in the orbit contribute 12*24/st windows.
        // The union has total edges. Equality certifies disjointness.
        if (288 % total || total * stabilizer(c) != 288) return;
        ++valid;
        rows.insert(mask);
    }

    bool solve(Mask left) const {
        if (!left) return true;
        int best = -1, minimum = int(rows.size()) + 1;
        for (int j = 0; j < 38; ++j) if ((left >> j) & 1) {
            int n = 0;
            for (Mask m : column[j]) if ((m & left) == m && ++n >= minimum) break;
            if (!n) return false;
            if (n < minimum) { minimum = n; best = j; }
        }
        for (Mask m : column[best])
            if ((m & left) == m && solve(left ^ m)) return true;
        return false;
    }

    void run() {
        Perm c;
        std::iota(c.begin(), c.end(), 0);
        do {
            if (c[1] < c[11]) visit(c);
        } while (std::next_permutation(c.begin() + 1, c.end()));
        for (Mask m : rows)
            for (int j = 0; j < 38; ++j)
                if ((m >> j) & 1) column[j].push_back(m);
        if (solve((Mask(1) << 38) - 1)) throw std::runtime_error("found cover");
        std::cout << valid << " valid orders, " << rows.size() << " masks, no cover\n";
    }
};

int main() {
    for (int i = 0; i < 3; ++i) {
        Group g;
        for (auto &p : g) {
            for (int &v : p) if (!(std::cin >> v)) return 2;
            Perm b = p;
            std::sort(b.begin(), b.end());
            for (int j = 0; j < 12; ++j) if (b[j] != j) return 2;
        }
        Search(g).run();
    }
}
