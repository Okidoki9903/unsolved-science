#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

struct Graph {
    int size;
    std::array<unsigned, 10> neighbors{};

    explicit Graph(const std::string& row) : size(row.empty() ? -1 : row.front() - 63) {
        if (size < 1 || size > 10 ||
            row.size() != std::size_t(1 + (size * (size - 1) / 2 + 5) / 6)) {
            throw std::runtime_error("Invalid small graph6 row");
        }
        int offset = 0;
        for (int j = 1; j < size; ++j) {
            for (int i = 0; i < j; ++i, ++offset) {
                const int value = row[1 + offset / 6] - 63;
                if (value < 0 || value > 63) {
                    throw std::runtime_error("Invalid graph6 character");
                }
                if (value & (1 << (5 - offset % 6))) {
                    neighbors[i] |= 1u << j;
                    neighbors[j] |= 1u << i;
                }
            }
        }
    }

    int maximum_degree() const {
        int result = 0;
        for (int v = 0; v < size; ++v) {
            result = std::max(result, std::popcount(neighbors[v]));
        }
        return result;
    }
};

class Solver {
public:
    Solver(const Graph& graph, int palette) : graph_(graph), palette_((1u << palette) - 1) {}

    bool alice_wins() {
        return visit((1u << graph_.size) - 1, 0, true);
    }

    std::uint64_t evaluated_states() const { return states_; }

private:
    const Graph& graph_;
    unsigned palette_;
    std::array<unsigned, 10> colors_{};
    std::unordered_map<std::uint64_t, bool> memo_;
    std::uint64_t states_ = 0;

    std::uint64_t canonical_key() const {
        std::array<unsigned, 10> renames{};
        unsigned next = 1;
        std::uint64_t key = 0;
        for (int i = 0; i < graph_.size; ++i) {
            const unsigned color = colors_[i];
            if (color && !renames[color]) {
                renames[color] = next++;
            }
            key |= std::uint64_t(renames[color]) << (4 * i);
        }
        return key;
    }

    bool visit(unsigned remaining, unsigned used, bool alice_turn) {
        if (!remaining) {
            return true;
        }
        const auto key = canonical_key();
        const auto previous = memo_.find(key);
        if (previous != memo_.end()) {
            return previous->second;
        }
        ++states_;
        std::array<unsigned, 10> options{};
        bool always_colorable = true;
        const unsigned unused = palette_ & ~used;
        const unsigned representatives = used | (unused & (0u - unused));
        for (unsigned vertices = remaining; vertices; vertices &= vertices - 1) {
            const int v = std::countr_zero(vertices);
            unsigned forbidden = 0;
            for (unsigned colored = graph_.neighbors[v] & ~remaining; colored; colored &= colored - 1) {
                const int u = std::countr_zero(colored);
                forbidden |= 1u << (colors_[u] - 1);
            }
            const unsigned legal = palette_ & ~forbidden;
            if (!legal) {
                // A permanently blocked vertex cannot become colorable later.
                return memo_.emplace(key, false).first->second;
            }
            always_colorable &= std::popcount(forbidden) + std::popcount(graph_.neighbors[v] & remaining)
                              < std::popcount(palette_);
            options[v] = legal & representatives;
        }
        if (always_colorable) {
            return memo_.emplace(key, true).first->second;
        }
        for (unsigned vertices = remaining; vertices; vertices &= vertices - 1) {
            const int v = std::countr_zero(vertices);
            for (unsigned legal = options[v]; legal; legal &= legal - 1) {
                const int color = std::countr_zero(legal);
                colors_[v] = color + 1;
                const bool child = visit(remaining ^ (1u << v), used | (1u << color), !alice_turn);
                colors_[v] = 0;
                if (child == alice_turn) {
                    return memo_.emplace(key, child).first->second;
                }
            }
        }
        return memo_.emplace(key, !alice_turn).first->second;
    }
};

struct Counts {
    std::uint64_t graphs = 0;
    std::uint64_t decisions = 0;
    std::uint64_t states = 0;
    std::uint64_t reversals = 0;
    std::array<std::uint64_t, 11> wins{};
};

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: coloring-game-search FILE.g6 [FILE.g6 ...]\n";
        return 2;
    }
    std::array<Counts, 11> totals{};
    try {
        for (int i = 1; i < argc; ++i) {
            std::ifstream stream(argv[i]);
            if (!stream) {
                throw std::runtime_error(std::string("Cannot read ") + argv[i]);
            }
            std::string row;
            while (std::getline(stream, row)) {
                if (!row.empty() && row.back() == '\r') {
                    row.pop_back();
                }
                const Graph graph(row);
                const int upper = graph.maximum_degree() + 1;
                auto& tally = totals[graph.size];
                ++tally.graphs;
                bool prior_win = false;
                for (int k = 1; k <= graph.size; ++k) {
                    bool win = k >= upper;
                    if (k > 1 && k < upper) {
                        Solver solver(graph, k);
                        win = solver.alice_wins();
                        ++tally.decisions;
                        tally.states += solver.evaluated_states();
                    }
                    tally.wins[k] += win;
                    if (prior_win && !win) {
                        ++tally.reversals;
                        std::cerr << "Reversal: " << row << " at " << k - 1 << " -> " << k << '\n';
                    }
                    prior_win = win;
                }
            }
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
    std::cout << "order,graphs,minimax_decisions,evaluated_states,win_to_loss_transitions,wins_by_palette\n";
    for (int n = 1; n <= 10; ++n) {
        const auto& tally = totals[n];
        if (!tally.graphs) {
            continue;
        }
        std::cout << n << ',' << tally.graphs << ',' << tally.decisions << ',' << tally.states
                  << ',' << tally.reversals << ',';
        for (int k = 1; k <= n; ++k) {
            std::cout << (k == 1 ? "" : ";") << tally.wins[k];
        }
        std::cout << '\n';
    }
}
