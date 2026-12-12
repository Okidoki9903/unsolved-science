#include <set>
// Exhaustive low-weight CSS logical search by simultaneous parity assignments.
// Input: n nc ns cap, then nc check rows and ns stabilizers as "weight indices...".
// Compile: c++ -std=c++20 -O3 parity_branch.cpp -o parity_branch
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::vector<std::uint64_t>;
using Support = std::vector<int>;

Support read_row(int n) {
    int weight;
    if (!(std::cin >> weight) || weight < 0 || weight > 16) throw std::runtime_error("row weight");
    Support result(weight);
    for (int& x : result)
        if (!(std::cin >> x) || x < 0 || x >= n) throw std::runtime_error("invalid site");
    std::sort(result.begin(), result.end());
    if (std::adjacent_find(result.begin(), result.end()) != result.end()) throw std::runtime_error("duplicate site");
    return result;
}

class Search {
    int n, depth, max_degree = 0;
    std::vector<Support> rows, incident;
    std::vector<Word> rowspace;
    std::vector<unsigned char> free;
    std::vector<int> marked;
    int epoch = 0;
    Word syndrome;
    std::vector<int> nonzero_blocks, position;
    unsigned odd_count=0;
    Support chosen, found;
    std::uint64_t nodes = 0;

    void toggle(int site) {
        for (int r : incident[site]) {
            const int j=r/64; const auto b=std::uint64_t(1)<<(r%64); const auto old=syndrome[j];
            if(old & b) --odd_count; else ++odd_count;
            syndrome[j]^=b;
            if(old==0){position[j]=nonzero_blocks.size();nonzero_blocks.push_back(j);}
            else if(syndrome[j]==0){int p=position[j], k=nonzero_blocks.back();nonzero_blocks[p]=k;position[k]=p;nonzero_blocks.pop_back();}
        }
    }

    bool independent(Word w, bool insert) {
        for (int i = int(w.size()) - 1; i >= 0; --i) {
            while (w[i]) {
                int p = 64 * i + std::bit_width(w[i]) - 1;
                if (rowspace[p].empty()) {
                    if (insert) rowspace[p] = std::move(w);
                    return true;
                }
                for (int j = 0; j <= i; ++j) w[j] ^= rowspace[p][j];
            }
        }
        return false;
    }

    Word word(const Support& sites) const {
        Word result((n + 63) / 64);
        for (int x : sites) result[x / 64] |= std::uint64_t(1) << (x % 64);
        return result;
    }

    bool search(int left) {
        ++nodes;
        const unsigned odd = odd_count;
        if (!odd) {
            if (!independent(word(chosen), false)) return false;
            found = chosen;
            std::sort(found.begin(), found.end());
            return true;
        }
        if (odd > unsigned(left * max_degree)) return false;

        // Fix all still undecided qubits of the chosen odd check at once.
        // Odd assignments are disjoint and exhaust all ways to repair it.
        int selected = -1, count = 100, disjoint = 0;
        if (++epoch == 1000000000) { std::fill(marked.begin(), marked.end(), 0); epoch = 1; }
        for (auto it=nonzero_blocks.rbegin();it!=nonzero_blocks.rend();++it) {
            const int j=*it;
            auto active = syndrome[j];
            while (active) {
                int bit = 63 - std::countl_zero(active);
                active ^= std::uint64_t(1) << bit;
                int r = j * 64 + bit;
                int candidates = 0;
                bool separate = true;
                for (int x : rows[r]) if (free[x]) {
                    ++candidates;
                    if (marked[x] == epoch) separate = false;
                }
                if (separate) {
                    if (++disjoint > left) return false;
                    for (int x : rows[r]) if (free[x]) marked[x] = epoch;
                }
                if (!candidates) return false;
                if (candidates < count) { count = candidates; selected = r; }
            }
        }
        Support sites;
        for (int x : rows[selected]) if (free[x]) { sites.push_back(x); free[x] = 0; }
        for (unsigned pattern = 1; pattern < (1u << sites.size()); ++pattern) {
            int weight = std::popcount(pattern);
            if (weight % 2 == 0 || weight > left) continue;
            for (unsigned i = 0; i < sites.size(); ++i) if ((pattern >> i) & 1) {
                toggle(sites[i]);
                chosen.push_back(sites[i]);
            }
            if (search(left - weight)) return true;
            chosen.resize(chosen.size() - weight);
            for (unsigned i = 0; i < sites.size(); ++i)
                if ((pattern >> i) & 1) toggle(sites[i]);
        }
        for (int x : sites) free[x] = 1;
        return false;
    }

public:
    Search(int width, int checks, int generators, int cap) :
        n(width), depth(cap), rows(checks), incident(n), rowspace(n),
        free(n, 1), marked(n, 0), syndrome((checks + 63) / 64), position((checks+63)/64) {
        for (int r = 0; r < checks; ++r) {
            rows[r] = read_row(n);
            for (int x : rows[r]) incident[x].push_back(r);
        }
        for (auto& column : incident) max_degree = std::max(max_degree, int(column.size()));
        for (int k = 0; k < generators; ++k) independent(word(read_row(n)), true);
    }

    void run(int orbit) {
        for (int first = n - 1; first >= 0; --first) {
            // first is the greatest occupied physical index.
            free[first] = 0;
            if (first % orbit != orbit - 1) continue;
            chosen.push_back(first);
            toggle(first);
            if (search(depth - 1)) break;
            toggle(first);
            chosen.pop_back();
        }
        std::cout << nodes;
        for (int x : found) std::cout << ' ' << x;
        std::cout << '\n';
    }
};

int main(int argc, char** argv) {
    try {
        int n, nc, ns, limit;
        if (!(std::cin >> n >> nc >> ns >> limit) || std::min({n,nc,ns,limit}) < 1) return 1;
        int period = (argc == 2) ? std::stoi(argv[1]) : 1;
        if (period < 1 || n % period) throw std::runtime_error("invalid orbit");
        Search(n, nc, ns, limit).run(period);
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}


