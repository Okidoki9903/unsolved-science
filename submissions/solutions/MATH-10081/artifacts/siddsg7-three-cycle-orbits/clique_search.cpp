#include <array>
#include <cstdint>
#include <iostream>
#include <string>

using Word = std::uint32_t;
constexpr int kOrbits = 8;
using Adjacency = std::array<Word, 3 * kOrbits>;

bool has_clique(const Adjacency& graph, Word candidates, int needed, bool complement) {
    if (needed == 1) {
        return candidates != 0;
    }
    while (__builtin_popcount(candidates) >= needed) {
        const int vertex = __builtin_ctz(candidates);
        candidates &= candidates - 1;
        const Word neighbors = complement ? ~graph[vertex] : graph[vertex];
        if (has_clique(graph, candidates & neighbors, needed - 1, complement)) {
            return true;
        }
    }
    return false;
}

void set_edge(Adjacency& graph, const int a, const int b, const bool adjacent) {
    const Word mask_a = Word(1) << a;
    const Word mask_b = Word(1) << b;
    graph[a] = (graph[a] & ~mask_b) | (adjacent ? mask_b : 0);
    graph[b] = (graph[b] & ~mask_a) | (adjacent ? mask_a : 0);
}

bool valid_extension(const Adjacency& graph, const int last) {
    const int vertex = 3 * last;
    const Word vertices = (Word(1) << (vertex + 3)) - 1;
    const Word others = vertices ^ (Word(1) << vertex);
    return !has_clique(graph, graph[vertex] & others, 4, false)
        && !has_clique(graph, ~graph[vertex] & others, 4, true);
}

struct Search {
    Adjacency graph{};
    std::array<std::uint64_t, kOrbits> attempted{};
    std::array<std::uint64_t, kOrbits> valid{};
    std::uint64_t four_set_exclusions=0;
    std::array<std::array<int, kOrbits>, kOrbits> gaps{};
    int maximum;
    std::array<std::array<int, kOrbits>, kOrbits> phases{};

    void connect(int a, int b, int phase) {
        const int degree = 2 - gaps[a][b];
        phases[a][b] = phase;
        for (int j = 0; j < 3; ++j) {
            for (int k = 0; k < 3; ++k) {
                const bool on_matching = ((k - j + 3) % 3 == phase);
                const bool adjacent = degree == 1 ? on_matching : degree == 2 && !on_matching;
                set_edge(graph, 3 * a + j, 3 * b + k, adjacent);
            }
        }
    }

    bool independent_four_avoids_every_orbit() const {
        // Intersect all orbit supports of independent fours. Empty intersection
        // means that each individual orbit is avoided by at least one four.
        Word common = (Word(1) << maximum) - 1;
        const Word vertices = (Word(1) << (3 * maximum)) - 1;
        for (int a = 0; a < 3 * maximum && common; ++a) {
            Word b_mask = vertices & ~graph[a] & ~((Word(1) << (a + 1)) - 1);
            while (b_mask && common) {
                const int b = __builtin_ctz(b_mask);
                b_mask &= b_mask - 1;
                Word c_mask = b_mask & ~graph[b];
                while (c_mask && common) {
                    const int c = __builtin_ctz(c_mask);
                    c_mask &= c_mask - 1;
                    Word d_mask = c_mask & ~graph[c];
                    while (d_mask && common) {
                        const int d = __builtin_ctz(d_mask);
                        d_mask &= d_mask - 1;
                        const Word support = (Word(1) << (a/3)) | (Word(1) << (b/3))
                            | (Word(1) << (c/3)) | (Word(1) << (d/3));
                        common &= support;
                    }
                }
            }
        }
        return common == 0;
    }

    void step(int orbit, int prior) {
        if (prior == orbit) {
            ++attempted[orbit];
            if (valid_extension(graph, orbit)) {
                ++valid[orbit];
                if (orbit + 1 < maximum) {
                    step(orbit + 1, 0);
                } else {
                    four_set_exclusions += independent_four_avoids_every_orbit();
                    std::cout << " witness";
                    for (int b = 1; b < maximum; ++b) {
                        for (int a = 0; a < b; ++a) {
                            std::cout << ' ' << phases[a][b];
                        }
                    }
                    std::cout << '\n';
                }
            }
            return;
        }
        const bool spans = (prior == 0)
            || (prior == 1 && orbit == 2 && gaps[0][1] == 2);
        const int options = spans || gaps[prior][orbit] == 2 ? 1 : 3;
        for (int phase = 0; phase < options; ++phase) {
            connect(prior, orbit, phase);
            step(orbit, prior + 1);
        }
    }

    void run() {
        for (int orbit = 0; orbit < maximum; ++orbit) {
            for (int a = 0; a < 3; ++a) {
                for (int b = a + 1; b < 3; ++b) {
                    set_edge(graph, 3 * orbit + a, 3 * orbit + b, true);
                }
            }
        }
        step(0, 0);
        std::cout << "attempted";
        for (int j = 0; j < maximum; ++j) {
            std::cout << ' ' << attempted[j];
        }
        std::cout << " valid";
        for (int j = 0; j < maximum; ++j) {
            std::cout << ' ' << valid[j];
        }
        std::cout << " four-set-exclusions " << four_set_exclusions << '\n';
    }
};

int main(int argc, char** argv) {
    if (argc < 2 || (argc - 2) % 3 != 0) {
        return 2;
    }
    const int maximum = std::stoi(argv[1]);
    if (maximum < 3 || maximum > kOrbits) {
        return 2;
    }
    Search search;
    search.maximum = maximum;
    for (int k = 2; k < argc; k += 3) {
        const int a = std::stoi(argv[k]);
        const int b = std::stoi(argv[k+1]);
        const int gap = std::stoi(argv[k+2]);
        if (a < 0 || a >= b || b >= maximum || gap < 1 || gap > 2) {
            return 2;
        }
        if (a == 0 && b != 1 && gap == 2) {
            return 2; // relabel the unique possible double-gap partner to vertex 1
        }
        search.gaps[a][b] = gap;
    }
    search.run();
}
