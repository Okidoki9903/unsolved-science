// Exact breadth-first search for the maximum terminal peg count.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>

constexpr unsigned max_order = 10;
using Mask = unsigned;

struct Graph {
    unsigned order;
    std::array<Mask, max_order> adjacent{};

    Mask full() const { return (1u << order) - 1; }

    void toggle(unsigned u, unsigned v) {
        adjacent[u] ^= 1u << v;
        adjacent[v] ^= 1u << u;
    }

    bool connected() const {
        Mask seen = 1;
        Mask pending = seen;
        while (pending != 0) {
            const unsigned vertex = std::countr_zero(pending);
            pending &= pending - 1;
            const Mask new_vertices = adjacent[vertex] & ~seen;
            pending |= new_vertices;
            seen |= new_vertices;
        }
        return seen == full();
    }
};

Graph from_graph6(std::string_view line) {
    if (line.empty()) throw std::runtime_error("empty graph6 line");
    const unsigned order = static_cast<unsigned char>(line.front()) - 63u;
    if (order == 0 || order > max_order || line.size() != 1 + (order * (order - 1) / 2 + 5) / 6) {
        throw std::runtime_error("unsupported graph6 order or length");
    }
    Graph graph{order};
    unsigned edge_index = 0;
    for (unsigned v = 1; v < order; ++v) {
        for (unsigned u = 0; u < v; ++u, ++edge_index) {
            const unsigned value = static_cast<unsigned char>(line[1 + edge_index / 6]) - 63u;
            if (value > 63) throw std::runtime_error("invalid graph6 character");
            if ((value >> (5 - edge_index % 6)) & 1u) graph.toggle(u, v);
        }
    }
    return graph;
}

int terminal_maximum(const Graph& graph, int minimum = 0) {
    std::array<bool, 1u << max_order> seen{};
    std::array<Mask, 1u << max_order> queue{};
    unsigned end = 0;
    const Mask full = graph.full();
    for (unsigned hole = 0; hole < graph.order; ++hole) {
        const Mask occupied = full ^ (1u << hole);
        queue[end++] = occupied;
        seen[occupied] = true;
    }
    for (unsigned cursor = 0; cursor < end; ++cursor) {
        const Mask occupied = queue[cursor];
        const int pegs = std::popcount(occupied);
        if (pegs < minimum) return -1;
        bool can_jump = false;
        const Mask holes = full ^ occupied;
        for (Mask centers = occupied; centers != 0; centers &= centers - 1) {
            const unsigned center = std::countr_zero(centers);
            const Mask neighbors = graph.adjacent[center];
            const Mask sources = neighbors & occupied;
            const Mask destinations = neighbors & holes;
            if (sources == 0 || destinations == 0) continue;
            can_jump = true;
            if (pegs == minimum) break;
            for (Mask from = sources; from != 0; from &= from - 1) {
                const Mask after_remove = occupied ^ (1u << center) ^ (from & (0u - from));
                for (Mask to = destinations; to != 0; to &= to - 1) {
                    const Mask after_jump = after_remove | (to & (0u - to));
                    if (!seen[after_jump]) {
                        seen[after_jump] = true;
                        queue[end++] = after_jump;
                    }
                }
            }
        }
        if (!can_jump) return pegs;
    }
    return -1;
}

struct Counts {
    unsigned order = 0;
    unsigned all_graphs = 0;
    unsigned connected = 0;
    unsigned connected_deletions = 0;
    unsigned affected_graphs = 0;
    unsigned decreasing_deletions = 0;
    int largest_decrease = 0;
};

void check(Graph& graph, std::string_view label, Counts& totals, std::ostream& witnesses) {
    ++totals.all_graphs;
    if (!graph.connected()) return;
    ++totals.connected;
    const int before = terminal_maximum(graph);
    bool affected = false;
    for (unsigned v = 1; v < graph.order; ++v) {
        for (unsigned u = 0; u < v; ++u) {
            if (!(graph.adjacent[v] & (1u << u))) continue;
            graph.toggle(u, v);
            if (graph.connected()) {
                ++totals.connected_deletions;
                if (before > 1 && terminal_maximum(graph, before) == -1) {
                    const int after = terminal_maximum(graph);
                    ++totals.decreasing_deletions;
                    affected = true;
                    totals.largest_decrease = std::max(totals.largest_decrease, before - after);
                    witnesses << graph.order << ',' << label << ',' << u << ',' << v << ','
                              << before << ',' << after << '\n';
                }
            }
            graph.toggle(u, v);
        }
    }
    totals.affected_graphs += affected;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "usage: fools-edge-deletion WITNESS.csv GRAPH6_FILE...\n";
        return 1;
    }
    std::ofstream witnesses(argv[1]);
    if (!witnesses) throw std::runtime_error("cannot open witness output");
    witnesses << "order,graph6,edge_u,edge_v,original,after_deletion\n";
    std::cout << "order,all_graphs,connected_graphs,connected_deletions,affected_graphs,"
                 "decreasing_deletions,largest_decrease\n";
    for (int arg = 2; arg < argc; ++arg) {
        std::ifstream input(argv[arg]);
        if (!input) throw std::runtime_error("cannot open graph6 file");
        Counts totals;
        for (std::string line; std::getline(input, line);) {
            if (!line.empty() && line.back() == '\r') line.pop_back();
            if (line.empty() || line == ">>graph6<<") continue;
            Graph graph = from_graph6(line);
            if (totals.order != 0 && totals.order != graph.order) {
                throw std::runtime_error("each graph6 file must contain just one order");
            }
            totals.order = graph.order;
            check(graph, line, totals, witnesses);
        }
        if (totals.order == 0) throw std::runtime_error("no graphs in file");
        std::cout << totals.order << ',' << totals.all_graphs << ',' << totals.connected << ','
                  << totals.connected_deletions << ',' << totals.affected_graphs << ','
                  << totals.decreasing_deletions << ',' << totals.largest_decrease << '\n' << std::flush;
    }
}
