// Exact low-weight CSS logical search without cyclic symmetry assumptions.
// Input: n, # checks, # stabilizers, cap then sparse rows in that order.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Bitset {
    std::array<uint64_t, 5> w{};
    void set(int j) { w[j / 64] |= uint64_t{1} << (j % 64); }
    bool get(int j) const { return (w[j / 64] >> (j % 64)) & 1; }
    int first() const {
        for (int i = 0; i < 5; ++i)
            if (w[i]) return i * 64 + std::countr_zero(w[i]);
        return -1;
    }
    Bitset& operator^=(const Bitset& other) {
        for (int i = 0; i < 5; ++i) w[i] ^= other.w[i];
        return *this;
    }
};

class Search {
    std::vector<std::vector<int>> supports;
    std::vector<Bitset> columns, pivots;
    std::vector<int> witness;
    std::uint64_t visited = 0;

    bool outside_span(Bitset v) const {
        for (int pivot; (pivot = v.first()) != -1;) {
            if (pivots[pivot].first() == -1) return true;
            v ^= pivots[pivot];
        }
        return false;
    }

    bool extend(Bitset support, Bitset syndrome, int root, int left) {
        ++visited;
        int row = syndrome.first();
        if (row < 0) {
            if (!outside_span(support)) return false;
            for (int i = 0; i < int(columns.size()); ++i)
                if (support.get(i)) witness.push_back(i);
            return true;
        }
        if (!left) return false;
        for (int q : supports[row]) {
            if (q <= root || support.get(q)) continue;
            auto next = support;
            next.set(q);
            auto syn = syndrome;
            syn ^= columns[q];
            if (extend(next, syn, root, left - 1)) return true;
        }
        return false;
    }

public:
    Search(int n, int m) : supports(m), columns(n), pivots(n) {}
    void read(int r) {
        for (int i = 0; i < int(supports.size()); ++i) {
            int weight; std::cin >> weight;
            for (int j = 0, q; j < weight; ++j) {
                std::cin >> q;
                supports[i].push_back(q);
                columns[q].set(i);
            }
        }
        for (int i = 0; i < r; ++i) {
            Bitset row;
            int weight; std::cin >> weight;
            for (int j = 0, q; j < weight; ++j) { std::cin >> q; row.set(q); }
            for (int pivot; (pivot = row.first()) >= 0;) {
                if (pivots[pivot].first() == -1) { pivots[pivot] = row; break; }
                row ^= pivots[pivot];
            }
        }
    }
    void run(int cap) {
        // A minimum logical has no proper nonempty syndrome-zero subset;
        // such a subset is logical itself or can be removed as a stabilizer.
        // Root at its least index. Every odd check in a growing subset must
        // have a still-unused qubit of the target logical at a larger index.
        for (int q = 0; q < int(columns.size()); ++q) {
            Bitset support;
            support.set(q);
            if (extend(support, columns[q], q, cap - 1)) break;
        }
        std::cout << (witness.empty() ? "unsat" : "sat") << ' ' << visited;
        for (int q : witness) std::cout << ' ' << q;
        std::cout << '\n';
    }
};

int main() {
    int n, m, r, cap;
    if (!(std::cin >> n >> m >> r >> cap) || n < 1 || n > 320 || m < 0 || m > 320 || r < 0 || cap < 1)
        return 1;
    Search search(n, m);
    search.read(r);
    search.run(cap);
}
