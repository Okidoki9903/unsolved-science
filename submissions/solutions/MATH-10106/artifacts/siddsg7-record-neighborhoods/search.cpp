// Standard 9x9 Sudoku completion and minimal transversal enumeration.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = __uint128_t;
using Grid = std::array<uint8_t, 81>;

constexpr Mask bit(int cell) { return Mask{1} << cell; }
constexpr Mask all_cells = bit(81) - 1;

int cardinality(Mask mask) {
    return std::popcount(static_cast<uint64_t>(mask))
        + std::popcount(static_cast<uint64_t>(mask >> 64));
}

int first_cell(Mask mask) {
    auto low = static_cast<uint64_t>(mask);
    return low ? std::countr_zero(low)
               : 64 + std::countr_zero(static_cast<uint64_t>(mask >> 64));
}

int box(int cell) {
    return (cell / 27) * 3 + (cell % 9) / 3;
}

Mask difference(const Grid& left, const Grid& right) {
    Mask result = 0;
    for (int cell = 0; cell < 81; ++cell)
        if (left[cell] != right[cell]) result |= bit(cell);
    return result;
}

std::array<Mask, 81> build_peers() {
    std::array<Mask, 81> peers{};
    for (int cell = 0; cell < 81; ++cell)
        for (int peer = 0; peer < 81; ++peer)
            if (peer != cell && (peer / 9 == cell / 9 || peer % 9 == cell % 9
                                 || box(peer) == box(cell)))
                peers[cell] |= bit(peer);
    return peers;
}

const auto peers = build_peers();

// Each retained clue must be able to change to some other digit. Every
// peer with that digit in the target must stay outside the clue set.
std::vector<std::vector<Mask>> necessary_blank_choices(const Grid& target, Mask kept) {
    std::array<Mask, 10> digit_locations{};
    for (int i = 0; i < 81; ++i) digit_locations[target[i]] |= bit(i);
    std::vector<std::vector<Mask>> requirements;
    for (Mask cells = kept; cells; cells &= cells - 1) {
        int cell = first_cell(cells);
        std::vector<Mask> alternatives;
        for (int d = 1; d <= 9; ++d) {
            if (d == target[cell]) continue;
            Mask blocked_by = peers[cell] & digit_locations[d];
            if (!(blocked_by & kept)) alternatives.push_back(blocked_by);
        }
        requirements.push_back(std::move(alternatives));
    }
    return requirements;
}

struct Sudoku {
    Grid grid{};
    std::array<unsigned, 9> row{}, col{}, boxes{};
    Mask remaining = all_cells;

    unsigned choices(int cell) const {
        return 511U & ~(row[cell / 9] | col[cell % 9] | boxes[box(cell)]);
    }

    void assign(int cell, unsigned digit_bit) {
        assert(choices(cell) & digit_bit);
        row[cell / 9] ^= digit_bit;
        col[cell % 9] ^= digit_bit;
        boxes[box(cell)] ^= digit_bit;
        remaining ^= bit(cell);
        grid[cell] = std::countr_zero(digit_bit) + 1;
    }

    void cancel(int cell, unsigned digit_bit) {
        row[cell / 9] ^= digit_bit;
        col[cell % 9] ^= digit_bit;
        boxes[box(cell)] ^= digit_bit;
        remaining ^= bit(cell);
        grid[cell] = 0;
    }

    // The visitor can stop the enumeration by returning true.
    template<class Visitor>
    bool solve(Visitor& visit) {
        if (!remaining) return visit(grid);
        int best_cell = -1;
        int best_count = 10;
        unsigned best_choices = 0;
        for (Mask cells = remaining; cells; cells &= cells - 1) {
            int cell = first_cell(cells);
            unsigned available = choices(cell);
            int count = std::popcount(available);
            if (count < best_count) {
                best_cell = cell;
                best_choices = available;
                best_count = count;
                if (count <= 1) break;
            }
        }
        while (best_choices) {
            unsigned d = best_choices & -best_choices;
            best_choices ^= d;
            assign(best_cell, d);
            bool done = solve(visit);
            cancel(best_cell, d);
            if (done) return true;
        }
        return false;
    }

    explicit Sudoku(const Grid& values, Mask clues) {
        for (; clues; clues &= clues - 1) {
            int cell = first_cell(clues);
            assign(cell, 1 << (values[cell] - 1));
        }
    }
};

bool has_private_completion(const Grid& target, Mask clues, int cell) {
    Sudoku trial(target, clues ^ bit(cell));
    unsigned choices = trial.choices(cell) & ~(1U << (target[cell] - 1));
    auto any_completion = [](const Grid&) { return true; };
    while (choices) {
        unsigned d = choices & -choices;
        choices ^= d;
        trial.assign(cell, d);
        bool found = trial.solve(any_completion);
        trial.cancel(cell, d);
        if (found) return true;
    }
    return false;
}

std::vector<Grid> private_completions(const Grid& target, Mask kept, int cell) {
    Sudoku trial(target, kept ^ bit(cell));
    unsigned choices = trial.choices(cell) & ~(1U << (target[cell] - 1));
    std::vector<Grid> result;
    auto save = [&result](const Grid& grid) {
        result.push_back(grid);
        return false;
    };
    while (choices) {
        unsigned d = choices & -choices;
        choices ^= d;
        trial.assign(cell, d);
        trial.solve(save);
        trial.cancel(cell, d);
    }
    return result;
}

void insert_minimal(std::vector<Mask>& edges, Mask edge) {
    if (std::any_of(edges.begin(), edges.end(),
                    [edge](Mask old) { return (old & edge) == old; })) return;
    std::erase_if(edges, [edge](Mask old) { return (old & edge) == edge; });
    edges.push_back(edge);
}

std::vector<Mask> minimal_edges(const std::vector<Grid>& completions,
                                const Grid& target, Mask allowed) {
    std::vector<Mask> edges;
    for (const Grid& other : completions) {
        if (&other == &target) continue;
        Mask edge = difference(target, other) & allowed;
        if (!edge) return {0};
        insert_minimal(edges, edge);
    }
    return edges;
}

struct Counts {
    bool additions_only = false;
    uint64_t retained_bases = 0;
    uint64_t completion_total = 0;
    uint64_t most_completions = 0;
    uint64_t targets_with_enough_edges = 0;
    uint64_t transversal_nodes = 0;
    uint64_t large_transversals = 0;
    uint64_t large_minimal = 0;
    uint64_t different_grid_large_minimal = 0;
    std::array<uint64_t, 82> by_size{};
    std::array<uint64_t, 82> by_size_changed_grid{};
};

void report_puzzle(const Grid& target, Mask clues) {
    for (int i = 0; i < 81; ++i)
        std::cout << ((clues & bit(i)) ? char('0' + target[i]) : '.');
    std::cout << '\n';
}

void transversals(const std::vector<Mask>& edges, const Grid& target,
                  const Grid& original, Mask kept, Mask chosen, Mask available,
                  const std::vector<std::vector<Mask>>& requirements,
                  int min_size, Counts& counts) {
    ++counts.transversal_nodes;
    for (const auto& requirement : requirements)
        if (std::none_of(requirement.begin(), requirement.end(),
                         [chosen](Mask blocked_by) { return !(blocked_by & chosen); }))
            return;
    Mask private_cells = 0;
    Mask next = 0;
    int shortest = 82;
    int unhit = 0;
    for (Mask edge : edges) {
        Mask hit = edge & chosen;
        if (hit) {
            if ((hit & (hit - 1)) == 0) private_cells |= hit;
        } else {
            ++unhit;
            Mask choices = edge & available;
            int count = cardinality(choices);
            if (count < shortest) {
                if (!count) return;
                shortest = count;
                next = choices;
            }
        }
    }
    if (private_cells != chosen) return;
    int size = cardinality(chosen);
    if (size + unhit < min_size) return;
    if (!next) {
        ++counts.large_transversals;
        Mask clues = chosen | kept;
        if (!counts.additions_only) {
            for (Mask cells = kept; cells; cells &= cells - 1)
                if (!has_private_completion(target, clues, first_cell(cells))) return;
        }
        ++counts.large_minimal;
        counts.different_grid_large_minimal += (target != original);
        ++counts.by_size[cardinality(clues)];
        counts.by_size_changed_grid[cardinality(clues)] += (target != original);
        if (!counts.additions_only) report_puzzle(target, clues);
        return;
    }
    // Partition the extension set by its first element in this uncovered edge.
    for (; next; next &= next - 1) {
        Mask selected = next & -next;
        available ^= selected;
        transversals(edges, target, original, kept, chosen | selected, available,
                     requirements, min_size, counts);
    }
}

void analyze_base(const Grid& original, Mask anchor, Mask removed,
                  int min_size, Counts& counts) {
    Mask kept = anchor ^ removed;
    Sudoku search(original, kept);
    std::vector<Grid> completions;
    auto store = [&completions](const Grid& grid) {
        completions.push_back(grid);
        return false;
    };
    search.solve(store);
    assert(!completions.empty());
    ++counts.retained_bases;
    counts.completion_total += completions.size();
    counts.most_completions = std::max<uint64_t>(counts.most_completions, completions.size());
    if (completions.size() <= static_cast<size_t>(min_size)) return;
    std::array<std::vector<Grid>, 81> witnesses;
    Mask witness_cells = 0;
    for (const Grid& target : completions) {
        Mask allowed = (all_cells ^ anchor) | (removed & difference(target, original));
        if (counts.additions_only) {
            auto edges = minimal_edges(completions, target, allowed);
            if (edges.size() >= static_cast<size_t>(min_size) && edges[0] != 0) {
                ++counts.targets_with_enough_edges;
                transversals(edges, target, original, kept, 0, allowed, {}, min_size, counts);
            }
            continue;
        }
        auto requirements = necessary_blank_choices(target, kept);
        if (std::any_of(requirements.begin(), requirements.end(),
                        [](const auto& r) { return r.empty(); })) continue;
        for (const auto& requirement : requirements)
            if (requirement.size() == 1) allowed &= ~requirement[0];
        std::vector<Mask> edges = minimal_edges(completions, target, allowed);
        if (edges.size() < static_cast<size_t>(min_size) || edges[0] == 0) continue;
        requirements.clear();
        for (Mask cells = kept; cells; cells &= cells - 1) {
            int cell = first_cell(cells);
            if (!(witness_cells & bit(cell))) {
                witnesses[cell] = private_completions(original, kept, cell);
                witness_cells |= bit(cell);
            }
            assert(!witnesses[cell].empty());
            std::vector<Mask> alternatives;
            Mask intersection = allowed;
            for (const Grid& witness : witnesses[cell]) {
                Mask changes = difference(witness, target) & allowed;
                intersection &= changes;
                if (!changes) {
                    alternatives = {0};
                    break;
                }
                insert_minimal(alternatives, changes);
            }
            if (intersection) {
                allowed &= ~intersection;
                edges = minimal_edges(completions, target, allowed);
                if (edges.size() < static_cast<size_t>(min_size) || edges[0] == 0) break;
            }
            requirements.push_back(std::move(alternatives));
        }
        if (edges.size() < static_cast<size_t>(min_size) || edges[0] == 0) continue;
        std::erase_if(requirements, [allowed](const auto& requirement) {
            return std::any_of(requirement.begin(), requirement.end(),
                               [allowed](Mask blocked_by) { return !(blocked_by & allowed); });
        });
        ++counts.targets_with_enough_edges;
        transversals(edges, target, original, kept, 0, allowed, requirements, min_size, counts);
    }
}

void enumerate_deletions(const Grid& original, Mask anchor, Mask candidates,
                         Mask removed, int left, int min_size, Counts& counts) {
    if (!left) {
        analyze_base(original, anchor, removed, min_size, counts);
        return;
    }
    while (cardinality(candidates) >= left) {
        Mask next = candidates & -candidates;
        candidates ^= next;
        enumerate_deletions(original, anchor, candidates, removed | next,
                            left - 1, min_size, counts);
    }
}

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5)
        throw std::runtime_error("usage: search deletions min-total-clues anchor [additions-only]");
    int deletions = std::stoi(argv[1]);
    int minimum = std::stoi(argv[2]);
    const std::string puzzle = argv[3];
    assert(puzzle.size() == 81);
    Grid givens{};
    Mask anchor = 0;
    for (int i = 0; i < 81; ++i) {
        if (puzzle[i] == '.') continue;
        assert(puzzle[i] >= '1' && puzzle[i] <= '9');
        givens[i] = puzzle[i] - '0';
        anchor |= bit(i);
    }
    assert(cardinality(anchor) == 40);
    Grid original{};
    int solutions = 0;
    Sudoku initial(givens, anchor);
    auto check_initial = [&](const Grid& grid) {
        original = grid;
        return ++solutions == 2;
    };
    initial.solve(check_initial);
    assert(solutions == 1);
    for (Mask cells = anchor; cells; cells &= cells - 1)
        assert(has_private_completion(original, anchor, first_cell(cells)));
    assert(deletions >= 0 && deletions <= 40 && minimum >= 1 && minimum <= 81);
    Counts stats;
    if (argc == 5) {
        assert(std::string(argv[4]) == "additions-only");
        stats.additions_only = true;
    }
    // An unchanged proper anchor is the only candidate with zero replacements.
    if (deletions == 0 && minimum <= 40) {
        stats.retained_bases = stats.completion_total = stats.most_completions = 1;
        stats.large_transversals = stats.large_minimal = stats.by_size[40] = 1;
        if (!stats.additions_only) report_puzzle(original, anchor);
    } else {
        int min_size = std::max(1, minimum - (40 - deletions));
        enumerate_deletions(original, anchor, anchor, 0, deletions, min_size, stats);
    }
    std::cout << deletions << ',' << minimum << ',' << stats.retained_bases << ','
              << stats.completion_total << ',' << stats.most_completions << ','
              << stats.targets_with_enough_edges << ',' << stats.transversal_nodes << ','
              << stats.large_transversals << ',' << stats.large_minimal << ','
              << stats.different_grid_large_minimal << '\n';
    for (int size = minimum; size <= 81; ++size)
        if (stats.by_size[size])
            std::cout << "size " << size << ' ' << stats.by_size[size] << ' '
                      << stats.by_size_changed_grid[size] << '\n';
}
