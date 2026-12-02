// Second implementation. Build the edge clauses over labeled five-subsets and
// search partial edit assignments. Enumerate cyclic masks by adding free bits.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

constexpr int n = 43, edge_count = n * (n - 1) / 2;
constexpr int mask_count = 1 << (n / 2), full = mask_count - 1;
constexpr int radius = 21;
using EdgeSet = std::bitset<edge_count>;
using Five = std::array<int, 5>;

int length(int delta) {
    delta = std::abs(delta) % n;
    return std::min(delta, n - delta);
}

template<class Visit>
void five_sets(const Visit& visit) {
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b)
            for (int c = b + 1; c < n; ++c)
                for (int d = c + 1; d < n; ++d)
                    for (int e = d + 1; e < n; ++e)
                        visit(Five{a,b,c,d,e});
}

std::set<int> equivalents(int seed) {
    std::set<int> output;
    for (int multiplier = 1; multiplier < n; ++multiplier) {
        int image = 0;
        for (int step = 1; step <= n / 2; ++step) {
            if (seed & (1 << (step - 1)))
                image |= 1 << (length(multiplier * step) - 1);
        }
        output.insert(image);
        output.insert(full ^ image);
    }
    return output;
}

void check_census() {
    std::map<int,int> witness;
    five_sets([&](Five vertices) {
        int mask = 0, highest = 0;
        std::array<int,22> counts{};
        for (int i = 0; i < 5; ++i) {
            for (int j = 0; j < i; ++j) {
                int d = length(vertices[i] - vertices[j]);
                mask |= 1 << (d - 1);
                highest = std::max(highest, ++counts[d]);
            }
        }
        witness[mask] = std::max(witness[mask], (n + highest - 1) / highest);
    });
    std::vector<int> lower(mask_count);
    for (auto [used,bound] : witness) {
        int free = full ^ used;
        for (int sub = free;; sub = (sub - 1) & free) {
            lower[used | sub] = std::max(lower[used | sub], bound);
            if (!sub) break;
        }
    }
    std::map<int,int> histogram;
    std::set<int> remaining;
    for (int mask = 0; mask < mask_count; ++mask) {
        int bound = lower[mask] + lower[full ^ mask];
        ++histogram[bound];
        if (bound <= radius) remaining.insert(mask);
    }
    auto expected = equivalents(1751619);
    expected.merge(equivalents(6122));
    if (expected != remaining) throw std::runtime_error("exception list disagrees");
    for (auto [bound,count] : histogram) std::cout << bound << " " << count << "\n";
    std::cout << "Exceptional masks " << remaining.size() << "\n";
}

// An implication has up to two antecedents (oppositely colored edges).
// If all are edited, at least one of the consequent edges must be edited.
struct Implication {
    std::array<int,2> antecedent{-1,-1};
    EdgeSet consequent;
    std::array<int,10> candidate_ids{};
    int candidate_count = 0;
};

struct Solver {
    std::array<std::array<int,n>,n> id{};
    std::array<int,edge_count> step{};
    std::vector<Implication> clauses;
    std::array<std::vector<int>,edge_count> watchers;
    std::vector<int> initial;
    std::uint64_t nodes = 0;

    explicit Solver(int seed) {
        int next = 0;
        for (int a = 0; a < n; ++a) {
            for (int b = a+1; b < n; ++b) {
                id[a][b] = id[b][a] = next;
                step[next++] = length(a-b);
            }
        }
        five_sets([&](Five vertices) {
            std::array<std::vector<int>,2> color;
            for (int j = 0; j < 5; ++j)
                for (int k = j+1; k < 5; ++k) {
                    int edge = id[vertices[j]][vertices[k]];
                    color[(seed >> (step[edge]-1)) & 1].push_back(edge);
                }
            for (int c = 0; c < 2; ++c) {
                const auto& guards = color[1-c];
                if (guards.size() > 2) continue;
                Implication row;
                std::copy(guards.begin(), guards.end(), row.antecedent.begin());
                for (int edge : color[c]) row.consequent.set(edge);
                std::copy(color[c].begin(), color[c].end(), row.candidate_ids.begin());
                row.candidate_count = static_cast<int>(color[c].size());
                int number = static_cast<int>(clauses.size());
                clauses.push_back(row);
                for (int edge : guards) watchers[edge].push_back(number);
                if (guards.empty()) initial.push_back(number);
            }
        });
    }

    std::vector<int> after_edit(int edge, const EdgeSet& edits,
                                const std::vector<int>& current) const {
        std::vector<int> active;
        for (int i : current) {
            if (!clauses[i].consequent.test(edge)) active.push_back(i);
        }
        for (int i : watchers[edge]) {
            const auto& row = clauses[i];
            bool triggered = true;
            for (int guard : row.antecedent) {
                if (guard >= 0 && !edits.test(guard)) triggered = false;
            }
            if (triggered && (row.consequent & edits).none()) active.push_back(i);
        }
        return active;
    }

    bool feasible(const EdgeSet& edits, EdgeSet blocked, const std::vector<int>& current) {
        ++nodes;
        if (current.empty()) return true;
        const int room = radius - static_cast<int>(edits.count());
        if (!room) return false;
        // Bucket by domain size. Traverse the buckets in reverse insertion
        // order for a different packing and branch order than the Python run.
        std::array<std::vector<int>,11> buckets;
        for (int i : current) {
            int size = static_cast<int>((clauses[i].consequent & ~blocked).count());
            if (!size) return false;
            buckets[size].push_back(i);
        }
        EdgeSet occupied;
        int packed = 0, chosen_clause = -1;
        for (const auto& bucket : buckets) {
            for (auto it = bucket.rbegin(); it != bucket.rend(); ++it) {
                EdgeSet options = clauses[*it].consequent & ~blocked;
                if (chosen_clause < 0) chosen_clause = *it;
                if ((options & occupied).none()) {
                    occupied |= options;
                    if (++packed > room) return false;
                }
            }
        }
        const auto& choice = clauses[chosen_clause];
        for (int j = 0; j < choice.candidate_count; ++j) {
            int edge = choice.candidate_ids[j];
            if (blocked.test(edge)) continue;
            EdgeSet next = edits;
            next.set(edge);
            if (feasible(next, blocked, after_edit(edge,next,current))) return true;
            blocked.set(edge);
        }
        return false;
    }

    void verify(int seed) {
        if (initial.empty()) throw std::runtime_error("unexpected empty initial set");
        // Any edited edge in this initial clique can be translated to {0,d}.
        std::set<int> lengths;
        for (int i = 0; i < edge_count; ++i)
            if (clauses[initial.back()].consequent.test(i)) lengths.insert(step[i]);
        for (int d : lengths) {
            int edge = id[0][d];
            EdgeSet edits;
            edits.set(edge);
            if (feasible(edits, {}, after_edit(edge,edits,initial)))
                throw std::runtime_error("relaxation has a feasible assignment");
        }
        std::cout << "Center " << seed << " excluded through radius " << radius
                  << " (" << nodes << " nodes)\n" << std::flush;
    }
};

int main() {
    check_census();
    for (int seed : {6122,1751619}) Solver(seed).verify(seed);
    std::cout << "PASS\n";
}
