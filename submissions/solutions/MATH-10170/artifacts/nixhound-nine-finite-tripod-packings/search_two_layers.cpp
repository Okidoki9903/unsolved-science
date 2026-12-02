// Build with g++ -O3 -std=c++17. Inputs and outputs are zero-based integer triples.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>

using Point = std::array<int, 3>;
using Packing = std::vector<Point>;
using Mask = __uint128_t;

bool compatible(const Point& p, const Point& q) {
    int less = 0, greater = 0;
    for (int i = 0; i < 3; ++i) {
        less += p[i] < q[i];
        greater += p[i] > q[i];
    }
    return less >= 2 || greater >= 2;
}

int first_bit(Mask mask) {
    const auto low = static_cast<std::uint64_t>(mask);
    if (low) return __builtin_ctzll(low);
    return 64 + __builtin_ctzll(static_cast<std::uint64_t>(mask >> 64));
}

struct CliqueSearch {
    std::vector<Mask> neighbors;
    std::vector<int> selected;
    int target, nodes = 0;

    // Greedy coloring bounds clique size. A work limit keeps difficult
    // repairs bounded; only explicitly found cliques are used.
    bool find(Mask candidates) {
        if (static_cast<int>(selected.size()) >= target) return true;
        if (++nodes > 14000) return false;
        int order[128], bounds[128], length = 0, color = 0;
        Mask remaining = candidates;
        while (remaining) {
            ++color;
            Mask independent = remaining;
            while (independent) {
                int v = first_bit(independent);
                Mask bit = Mask(1) << v;
                remaining ^= bit;
                independent ^= bit;
                independent &= ~neighbors[v];
                order[length] = v;
                bounds[length++] = color;
            }
        }
        for (int i = length - 1; i >= 0; --i) {
            if (static_cast<int>(selected.size()) + bounds[i] < target || nodes > 14000)
                return false;
            int v = order[i];
            selected.push_back(v);
            if (find(candidates & neighbors[v])) return true;
            selected.pop_back();
            candidates ^= Mask(1) << v;
        }
        return false;
    }
};

struct Search {
    int side;
    std::mt19937 rng;
    int draw(int count) { return rng() % count; }

    void repair(Packing& packing, int axis, int first) {
        const int a = (axis + 1) % 3, b = (axis + 2) % 3;
        const int window = draw(4) ? std::min(side - 1, 4) : side - 1;
        const int second = (first + 1 + draw(window)) % side;
        Packing fixed, candidates;
        for (auto p : packing)
            if (p[axis] != first && p[axis] != second) fixed.push_back(p);

        for (int layer : {first, second}) {
            // Fixed points on other layers constrain a candidate only if
            // they share its row or column. Both shared-axis tests are strict.
            std::vector<int> x_low(side), y_low(side), x_high(side, side), y_high(side, side);
            for (auto p : fixed) {
                int x = p[a], y = p[b];
                if (p[axis] < layer) {
                    x_low[y] = std::max(x_low[y], x + 1);
                    y_low[x] = std::max(y_low[x], y + 1);
                } else {
                    x_high[y] = std::min(x_high[y], x);
                    y_high[x] = std::min(y_high[x], y);
                }
            }
            for (int x = 0; x < side; ++x) {
                for (int y = y_low[x]; y < y_high[x]; ++y) {
                    if (x < x_low[y] || x >= x_high[y]) continue;
                    Point p;
                    p[a] = x; p[b] = y; p[axis] = layer;
                    candidates.push_back(p);
                }
            }
        }
        if (candidates.empty() || candidates.size() > 127) return;
        std::shuffle(candidates.begin(), candidates.end(), rng);
        const int count = candidates.size();
        CliqueSearch cliques;
        cliques.neighbors.resize(count);
        for (int i = 0; i < count; ++i)
            for (int j = 0; j < i; ++j)
                if (compatible(candidates[i], candidates[j])) {
                    cliques.neighbors[i] |= Mask(1) << j;
                    cliques.neighbors[j] |= Mask(1) << i;
                }
        const int removed = packing.size() - fixed.size();
        for (int target = removed + 1; target >= std::max(removed, 1); --target) {
            cliques.target = target;
            cliques.nodes = 0;
            cliques.selected.clear();
            if (cliques.find((Mask(1) << count) - 1)) {
                for (int i : cliques.selected) fixed.push_back(candidates[i]);
                packing.swap(fixed);
                return;
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 7) {
        std::cerr << "usage: search_two_layers INPUT SIDE SEED ITERATIONS OUTPUT TARGET\n";
        return 2;
    }
    const int side = std::stoi(argv[2]), iterations = std::stoi(argv[4]), target = std::stoi(argv[6]);
    if (side < 2 || side > 64 || iterations <= 0) return 2;
    Search search{side, std::mt19937(std::stoul(argv[3]))};
    std::ifstream input(argv[1]);
    Packing parent;
    Point p;
    while (input >> p[0] >> p[1] >> p[2]) {
        for (int v : p) if (v < 0 || v >= side) return 2;
        for (auto q : parent) if (!compatible(p, q)) return 2;
        parent.push_back(p);
    }
    if (parent.empty()) return 2;
    Packing current = parent, best = parent;
    int last_restart = 0;
    for (int iteration = 0; iteration < iterations; ++iteration) {
        if (iteration - last_restart > 400) {
            current = search.draw(10) < 8 ? best : parent;
            const int layers = 1 + search.draw(4);
            for (int i = 0; i < layers; ++i) {
                int axis = search.draw(3), value = search.draw(side);
                current.erase(std::remove_if(current.begin(), current.end(),
                    [&](Point q) { return q[axis] == value; }), current.end());
            }
            last_restart = iteration;
        }
        int axis = search.draw(3), value = search.draw(side);
        search.repair(current, axis, value);
        if (current.size() > best.size()) {
            best = current;
            last_restart = iteration;
            if (static_cast<int>(best.size()) >= target) break;
        }
    }
    std::ofstream out(argv[5]);
    for (auto q : best) out << q[0] << ' ' << q[1] << ' ' << q[2] << '\n';
    return out ? 0 : 1;
}
