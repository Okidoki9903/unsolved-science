// Largest member of size four. Print the surviving graph, singleton mask,
// and the weighted maxima for its five- and six-point faces in mask order.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Mask = std::uint32_t;
using std::popcount;

int edge_index(int i, int j) {
    if (i > j) std::swap(i, j);
    return j * (j - 1) / 2 + i;
}

bool has_edge(Mask graph, int i, int j) {
    return (graph >> edge_index(i, j)) & 1u;
}

Mask canonical_graph(int n, Mask graph) {
    std::array<int, 8> degree{}, vertices{};
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i)
            if (has_edge(graph, i, j)) { ++degree[i]; ++degree[j]; }
    std::iota(vertices.begin(), vertices.end(), 0);
    std::sort(vertices.begin(), vertices.begin() + n, [&](int a, int b) {
        return std::pair(degree[a], a) < std::pair(degree[b], b);
    });
    Mask best = ~Mask(0);
    auto visit = [&](auto&& self, int first) -> void {
        if (first == n) {
            Mask image = 0;
            for (int j = 1; j < n; ++j)
                for (int i = 0; i < j; ++i)
                    if (has_edge(graph, vertices[i], vertices[j]))
                        image |= 1u << edge_index(i, j);
            best = std::min(best, image);
            return;
        }
        int end = first + 1;
        while (end < n && degree[vertices[end]] == degree[vertices[first]]) ++end;
        do { self(self, end); }
        while (std::next_permutation(vertices.begin() + first, vertices.begin() + end));
    };
    visit(visit, 0);
    return best;
}

std::set<Mask> graph_representatives() {
    std::set<Mask> graphs{0};
    for (int n = 2; n <= 8; ++n) {
        std::set<Mask> next;
        for (Mask graph : graphs)
            for (Mask neighbours = 0; neighbours < (1u << (n - 1)); ++neighbours)
                next.insert(canonical_graph(n, graph | (neighbours << edge_index(0, n - 1))));
        graphs.swap(next);
    }
    return graphs;
}

std::vector<Mask> subsets(int n, int size) {
    std::vector<Mask> result;
    for (Mask t = 1; t < (1u << n); ++t)
        if (popcount(t) == size) result.push_back(t);
    return result;
}

std::array<Mask, 256> edge_coverage(int n, Mask graph) {
    std::array<Mask, 256> covered{};
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (!has_edge(graph, i, j)) continue;
            Mask edge = (1u << i) | (1u << j);
            for (Mask t = edge; t < (1u << n); ++t)
                if ((t & edge) == edge) covered[t] |= edge;
        }
    }
    return covered;
}

bool passes_quartet_bound(const std::array<Mask, 256>& edges, Mask singles, int base) {
    static const auto triples = subsets(8, 3), quartets = subsets(8, 4);
    std::array<bool, 256> allowed{};
    int available = base, weighted = 5 * base;
    for (Mask t : triples) {
        allowed[t] = ((singles & t) | edges[t]) != t;
        available += allowed[t];
    }
    for (Mask q : quartets) {
        Mask covered = (singles & q) | edges[q];
        int count = 0;
        bool compatible = false;
        for (Mask points = q; points; points &= points - 1) {
            Mask point = points & -points;
            if (!allowed[q ^ point]) continue;
            ++count;
            if (!(covered & point)) compatible = true;
        }
        available += covered != q;
        weighted += covered == q ? count : 5 + int(compatible);
    }
    return available >= 81 && weighted >= 5 * 81;
}

int local_maximum(int n, Mask graph, Mask singles) {
    auto covered = edge_coverage(n, graph);
    for (Mask t = 1; t < (1u << n); ++t) covered[t] |= t & singles;
    std::vector<Mask> quartets;
    for (Mask q : subsets(n, 4))
        if (covered[q] != q) quartets.push_back(q);

    // Each entry records quartets containing the triple, and those it kills alone.
    std::vector<std::pair<Mask, Mask>> effects;
    for (Mask t : subsets(n, 3)) {
        if (covered[t] == t) continue;
        Mask containing = 0, killed = 0;
        for (unsigned j = 0; j < quartets.size(); ++j) {
            Mask q = quartets[j];
            if ((q & t) != t) continue;
            containing |= 1u << j;
            if ((q ^ t) & covered[q]) killed |= 1u << j;
        }
        effects.emplace_back(containing, killed);
    }
    int best = 0, weight = n == 5 ? 2 : 3;
    auto visit = [&](auto&& self, int j, Mask seen, Mask dead, int score) -> void {
        int quartet_score = 5 * (int(quartets.size()) - popcount(dead));
        best = std::max(best, score + quartet_score);  // Omit all remaining triples.
        if (score + weight * (int(effects.size()) - j) + quartet_score <= best) return;
        auto [incidence, killed] = effects[j];
        self(self, j + 1, seen | incidence, dead | killed | (seen & incidence), score + weight);
        self(self, j + 1, seen, dead, score);
    };
    visit(visit, 0, 0, 0, 0);
    return best;
}

int face_maximum(Mask face, Mask graph, Mask singles) {
    static std::array<std::unordered_map<Mask, int>, 7> cache;
    Mask subgraph = 0, subsingles = 0;
    std::vector<int> vertices;
    for (int v = 0; v < 8; ++v) {
        if (!(face & (1u << v))) continue;
        int j = int(vertices.size());
        if (singles & (1u << v)) subsingles |= 1u << j;
        for (int i = 0; i < j; ++i)
            if (has_edge(graph, vertices[i], v)) subgraph |= 1u << edge_index(i, j);
        vertices.push_back(v);
    }
    int n = int(vertices.size());
    Mask key = (subgraph << n) | subsingles;
    auto [it, fresh] = cache[n].try_emplace(key, 0);
    if (fresh) it->second = local_maximum(n, subgraph, subsingles);
    return it->second;
}

int main() {
    auto graphs = graph_representatives();
    int first_pass = 0, last_pass = 0;
    for (Mask graph : graphs) {
        auto edges = edge_coverage(8, graph);
        for (Mask singles = 0; singles < 256; ++singles) {
            if (edges[singles]) continue;  // A selected edge would be a union of singletons.
            int base = popcount(graph) + popcount(singles);
            if (!passes_quartet_bound(edges, singles, base)) continue;
            ++first_pass;
            std::vector<int> bounds;
            for (int n : {5, 6}) {
                int sum = 0;
                for (Mask face : subsets(8, n)) {
                    int bound = face_maximum(face, graph, singles);
                    bounds.push_back(bound);
                    sum += bound;
                }
                if (base + sum / (n == 5 ? 20 : 30) < 81) break;
                if (n == 6) {
                    ++last_pass;
                    std::cout << graph << ' ' << singles;
                    for (int bound : bounds) std::cout << ' ' << bound;
                    std::cout << '\n';
                }
            }
        }
    }
    std::cerr << graphs.size() << " graph types, " << first_pass
              << " candidates after the quartet bound, " << last_pass << " after face bounds.\n";
    if (graphs.size() != 12346 || first_pass != 1046 || last_pass != 6)
        throw std::runtime_error("Unexpected enumeration counts");
}
