#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Graph = std::vector<unsigned>;

struct SearchLimit {};

class Game {
    const Graph &edges;
    const int palette;
    const bool aliceMayPass;
    const size_t stateLimit;
    std::array<std::unordered_map<uint64_t, bool>, 2> memoByTurn;

    bool wins(std::array<unsigned, 16> colours, unsigned empty, bool alice) {
        if (!empty) return true;
        std::sort(colours.begin(), colours.begin() + palette);
        uint64_t key = 0;
        if (edges.size() * palette <= 64) {
            for (int c = 0; c < palette; ++c) key = (key << edges.size()) | colours[c];
        } else {
            // Color zero denotes an uncolored vertex in the packed state.
            for (int c = 0; c < palette; ++c) {
                for (unsigned set = colours[c]; set; set &= set - 1)
                    key |= uint64_t(c + 1) << (4 * __builtin_ctz(set));
            }
        }
        if (stateLimit && memoByTurn[0].size() + memoByTurn[1].size() >= stateLimit)
            throw SearchLimit{};
        auto &memo = memoByTurn[alice];
        if (auto it=memo.find(key); it!=memo.end()) return it->second;

        std::array<unsigned, 16> allowed{};
        unsigned threatened = 0;
        bool atRisk = false;
        int only = -1;
        for (unsigned scan=empty; scan; scan &= scan-1) {
            int u = __builtin_ctz(scan);
            for (int c=0; c<palette; ++c)
                if (!(edges[u] & colours[c])) allowed[u] |= 1u << c;
            if (!allowed[u]) return false;
            if (__builtin_popcount(allowed[u]) <= __builtin_popcount(edges[u] & empty))
                atRisk = true;
            if ((allowed[u] & (allowed[u]-1)) == 0 && (edges[u] & empty)) {
                threatened |= 1u << u;
                only = u;
            }
        }
        if (!atRisk) return true;
        if (!alice) {
            for (unsigned scan=threatened; scan; scan &= scan-1) {
                int u = __builtin_ctz(scan);
                for (unsigned nb=edges[u]&empty; nb; nb &= nb-1)
                    if (allowed[__builtin_ctz(nb)] & allowed[u]) return false;
            }
        }
        if (alice && aliceMayPass && wins(colours, empty, false)) {
            memo[key] = true;
            return true;
        }
        if (alice && only >= 0) {
            auto copy=colours;
            copy[__builtin_ctz(allowed[only])] |= 1u << only;
            if (wins(copy, empty ^ (1u << only), false)) {
                memo[key]=true;
                return true;
            }
        }
        for (unsigned scan=empty; scan; scan &= scan-1) {
            int u=__builtin_ctz(scan);
            // Uncoloured twins with the same permitted colours are interchangeable.
            unsigned earlier=empty & ((1u<<u)-1);
            bool twin=false;
            for (; earlier; earlier &= earlier-1) {
                int v=__builtin_ctz(earlier);
                unsigned other=~((1u<<u)|(1u<<v));
                if ((edges[u]&other)==(edges[v]&other)) { twin=true; break; }
            }
            if (twin) continue;
            for (unsigned bits=allowed[u]; bits; bits &= bits-1) {
                int c=__builtin_ctz(bits);
                if (c && colours[c]==colours[c-1]) continue;
                auto copy=colours;
                copy[c] |= 1u << u;
                if (wins(copy, empty ^ (1u<<u), !alice)==alice) {
                    memo[key]=alice;
                    return alice;
                }
            }
        }
        memo[key]=!alice;
        return !alice;
    }
public:
    Game(const Graph &edges, int palette, bool aliceMayPass = false, size_t stateLimit = 0)
        : edges(edges), palette(palette), aliceMayPass(aliceMayPass), stateLimit(stateLimit) {}
    bool play(bool aliceFirst = true) { return wins({}, (1u << edges.size()) - 1, aliceFirst); }
    bool playFrom(const std::array<unsigned, 16> &colours, unsigned empty, bool alice) {
        return wins(colours, empty, alice);
    }
};

// Short graph6, in the order (0,1), (0,2), (1,2), (0,3), ...
Graph readGraph6(const std::string &line) {
    if (line.empty() || line[0] < '?' || line[0] > 'O') throw std::invalid_argument("order");
    unsigned n = line[0] - '?';
    unsigned count = n < 2 ? 0 : n * (n - 1) / 2;
    if (line.size() != 1 + (count + 5) / 6) throw std::invalid_argument("length");
    Graph edges(n);
    unsigned bit = 0;
    for (unsigned v = 1; v < n; ++v)
        for (unsigned u = 0; u < v; ++u, ++bit) {
            auto value = static_cast<unsigned char>(line[1 + bit / 6]);
            if (value < '?' || value > '~') throw std::invalid_argument("data");
            if ((value - '?') & (32u >> (bit % 6))) {
                edges[u] |= 1u << v;
                edges[v] |= 1u << u;
            }
        }
    return edges;
}

bool colourable(const Graph &edges, std::array<unsigned, 16> &classes, int colours,
                int palette, unsigned empty) {
    if (!empty) return true;
    int selected = -1, saturation = -1, degree = -1;
    unsigned allowed = 0;
    for (unsigned remaining = empty; remaining; remaining &= remaining - 1) {
        int v = __builtin_ctz(remaining);
        unsigned mask = 0;
        for (int i = 0; i < colours; ++i)
            if (!(edges[v] & classes[i])) mask |= 1u << i;
        int num = colours - __builtin_popcount(mask);
        if (!mask && colours == palette) return false;
        int deg = __builtin_popcount(edges[v] & empty);
        if (num > saturation || (num == saturation && deg > degree)) {
            selected = v;
            saturation = num;
            degree = deg;
            allowed = mask;
        }
    }
    if (colours < palette) allowed |= 1u << colours;
    unsigned b = 1u << selected;
    for (; allowed; allowed &= allowed - 1) {
        int c = __builtin_ctz(allowed);
        classes[c] |= b;
        bool yes = colourable(edges, classes, colours + (c == colours), palette, empty ^ b);
        classes[c] ^= b;
        if (yes) return true;
    }
    return false;
}

// A marking-game win supplies a coloring-game strategy for the same palette
// and all larger palettes. The proof depends only on colored-neighbor counts.
class MarkingGame {
    const Graph &edges;
    const int palette;
    std::vector<int8_t> memo;

    bool wins(unsigned empty) {
        if (!empty) return true;
        if (memo[empty] >= 0) return memo[empty];
        bool alice = (edges.size() - __builtin_popcount(empty)) % 2 == 0;
        bool atRisk = false;
        for (unsigned m = empty; m; m &= m - 1) {
            unsigned neighborhood = edges[__builtin_ctz(m)];
            int markedNeighbors = __builtin_popcount(neighborhood & ~empty);
            if (markedNeighbors >= palette) return false;
            if (!alice && markedNeighbors == palette - 1 && (neighborhood & empty))
                return false;
            atRisk |= __builtin_popcount(neighborhood) >= palette;
        }
        if (!atRisk) return true;
        for (unsigned m = empty; m; m &= m - 1)
            if (wins(empty ^ (m & -m)) == alice) {
                memo[empty] = alice;
                return alice;
            }
        memo[empty] = !alice;
        return !alice;
    }
public:
    MarkingGame(const Graph &edges, int palette)
        : edges(edges), palette(palette), memo(1u << edges.size(), -1) {}
    bool play() { return wins((1u << edges.size()) - 1); }
};

struct Counters {
    uint64_t eligible = 0, colourable = 0, smallerWon = 0, unresolved = 0;
};

void addEdge(Graph &edges, unsigned u, unsigned v) {
    edges[u] |= 1u << v;
    edges[v] |= 1u << u;
}

int screenEightRootExtensions() {
    unsigned tails = 0;
    uint64_t boards = 0, largerLosingOpenings = 0;
    std::string record;
    while (std::cin >> record) {
        Graph base = readGraph6(record);
        if (base.size() != 8) return 2;
        ++tails;
        base.resize(11);
        for (unsigned v = 0; v < 8; ++v) {
            unsigned list;
            if (!(std::cin >> list) || !list || list >= 8) return 2;
            for (unsigned c = 0; c < 3; ++c)
                if (!(list & (1u << c))) addEdge(base, v, 8 + c);
        }
        for (unsigned pattern = 0; pattern < 8; ++pattern) {
            Graph edges = base;
            if (pattern & 1) addEdge(edges, 8, 9);
            if (pattern & 2) addEdge(edges, 8, 10);
            if (pattern & 4) addEdge(edges, 9, 10);
            ++boards;
            Game smaller(edges, 3), larger(edges, 4);
            for (unsigned v = 8; v < 11; ++v) {
                std::array<unsigned, 16> opening{};
                opening[0] = 1u << v;
                const unsigned remaining = ((1u << 11) - 1) ^ opening[0];
                if (larger.playFrom(opening, remaining, false)) continue;
                ++largerLosingOpenings;
                if (!smaller.playFrom(opening, remaining, false)) continue;
                std::cout << "Rooted reversal 3 root " << v << " masks";
                for (unsigned mask : edges) std::cout << ' ' << mask;
                std::cout << '\n';
                return 1;
            }
        }
    }
    std::cout << "Tails " << tails << " boards " << boards
              << " larger-losing openings " << largerLosingOpenings << '\n';
    return 0;
}

int screenGraph6(size_t stateLimit, int maxStartingPalette, int minStartingPalette) {
    std::array<Counters, 16> counters{};
    uint64_t graphs = 0;
    bool witness = false;
    std::string line;
    while (std::cin >> line) {
        auto edges = readGraph6(line);
        ++graphs;
        int degree = 0;
        for (unsigned neighbors : edges) degree = std::max(degree, __builtin_popcount(neighbors));
        std::array<unsigned, 16> classes{};
        std::array<int, 16> marking;
        marking.fill(-1);
        auto markingWins = [&](int k) {
            if (marking[k] < 0) marking[k] = MarkingGame(edges, k).play();
            return marking[k] == 1;
        };
        for (int k = minStartingPalette; k < degree && k <= maxStartingPalette; ++k) {
            auto &c = counters[k];
            ++c.eligible;
            if (!colourable(edges, classes, 0, k, (1u << edges.size()) - 1)) continue;
            ++c.colourable;
            try {
                bool guaranteed = markingWins(k);
                if (!guaranteed && !Game(edges, k, false, stateLimit).play()) continue;
                ++c.smallerWon;
                if (!guaranteed && !markingWins(k + 1) &&
                    !Game(edges, k + 1, false, stateLimit).play()) {
                    std::cout << "Counterexample " << k << " " << line << '\n';
                    witness = true;
                }
            } catch (const SearchLimit &) {
                ++c.unresolved;
                std::cout << "Unresolved " << k << " " << line << '\n';
            }
        }
    }
    std::cout << "Graphs " << graphs << '\n';
    std::cout << "Palette Eligible Colorable SmallerWon Unresolved\n";
    for (unsigned k = 3; k < counters.size(); ++k) {
        const auto &c = counters[k];
        if (c.eligible)
            std::cout << k << " " << c.eligible << " " << c.colourable << " "
                      << c.smallerWon << " " << c.unresolved << '\n';
    }
    return witness ? 1 : 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && std::string(argv[1]) == "graph6")
        return screenGraph6(argc > 2 ? std::strtoull(argv[2], nullptr, 10) : 0,
                            argc > 3 ? std::atoi(argv[3]) : 15,
                            argc > 4 ? std::max(3, std::atoi(argv[4])) : 3);
    if (argc == 2 && (std::string(argv[1]) == "solve" || std::string(argv[1]) == "position")) {
        // Each row contains the palette, order and one adjacency mask per vertex.
        // A position row then gives the turn (0 for Bob) and each vertex's color (0 if empty).
        bool fromPosition = std::string(argv[1]) == "position";
        int palette, n;
        while (std::cin >> palette >> n) {
            if (palette < 1 || palette > 15 || n < 0 || n > 16) return 2;
            Graph edges(n);
            for (unsigned &mask : edges) {
                if (!(std::cin >> mask) || mask >= (1u << n)) return 2;
            }
            for (int u = 0; u < n; ++u) {
                if (edges[u] & (1u << u)) return 2;
                for (int v = 0; v < u; ++v)
                    if (((edges[u] >> v) & 1u) != ((edges[v] >> u) & 1u)) return 2;
            }
            if (!fromPosition) {
                std::cout << Game(edges, palette).play() << '\n';
                continue;
            }
            int turn;
            if (!(std::cin >> turn) || (turn != 0 && turn != 1)) return 2;
            std::array<unsigned, 16> colours{};
            unsigned empty = 0;
            for (int v = 0; v < n; ++v) {
                int c;
                if (!(std::cin >> c) || c < 0 || c > palette) return 2;
                if (c == 0) {
                    empty |= 1u << v;
                } else {
                    if (edges[v] & colours[c - 1]) return 2;
                    colours[c - 1] |= 1u << v;
                }
            }
            std::cout << Game(edges, palette).playFrom(colours, empty, turn == 1) << '\n';
        }
        return 0;
    }
    return 2;
}
