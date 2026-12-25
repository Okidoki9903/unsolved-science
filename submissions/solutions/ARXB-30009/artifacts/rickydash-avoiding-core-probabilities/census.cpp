// Exhaustively enumerate asynchronous two- and three-variable Boolean systems.
// A rule is its truth-table bit mask. State bit i is the value of node i.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>

using Bits = std::uint32_t;
using Signature = std::vector<std::pair<int, int>>;

struct Face {
    int fixed, values;
    Bits states, proper_subfaces;
};
struct Rule {
    int support, arity, ones;
    std::array<Bits, 8> moves{};
    Bits invariant_faces{};
};
int bit_count(Bits x) { return __builtin_popcount(x); }

std::vector<Face> make_faces(int n) {
    std::vector<Face> faces;
    int states = 1 << n;
    for (int fixed = 0; fixed < states; ++fixed) {
        for (int v = 0; v < states; ++v) {
            if ((v & fixed) != v)
                continue;
            Bits inside = 0;
            for (int x = 0; x < states; ++x)
                if ((x & fixed) == v)
                    inside |= 1u << x;
            faces.push_back({fixed, v, inside, 0});
        }
    }
    for (auto &a : faces) {
        for (std::size_t j = 0; j < faces.size(); ++j) {
            auto b = faces[j].states;
            if (a.states != b && (a.states & b) == b)
                a.proper_subfaces |= 1u << j;
        }
    }
    return faces;
}

Rule make_rule(int n, int node, int mask, const std::vector<Face> &faces) {
    const int states = 1 << n;
    Rule r{};
    for (int x = 0; x < states; ++x) {
        int output = (mask >> x) & 1;
        int y = (x & ~(1 << node)) | (output << node);
        r.moves[x] = 1u << y;
        for (int j = 0; j < n; ++j)
            if (output != ((mask >> (x ^ (1 << j))) & 1))
                r.support |= 1 << j;
    }
    r.arity = bit_count(r.support);
    r.ones = bit_count(mask) / (1 << (n - r.arity));
    for (std::size_t j = 0; j < faces.size(); ++j) {
        bool invariant = true;
        for (int x = 0; x < states; ++x)
            if ((faces[j].states & (1u << x)) && !(faces[j].states & r.moves[x]))
                invariant = false;
        if (invariant)
            r.invariant_faces |= 1u << j;
    }
    return r;
}

bool strongly_connected(const std::array<int, 3> &inputs, int n) {
    // For each target, take the transitive closure of its effective regulators.
    auto reach = inputs;
    for (int i = 0; i < n; ++i)
        reach[i] |= 1 << i;
    for (int k = 0; k < n; ++k)
        for (int i = 0; i < n; ++i)
            if (reach[i] & (1 << k))
                reach[i] |= reach[k];
    for (int i = 0; i < n; ++i)
        if (reach[i] != (1 << n) - 1)
            return false;
    return true;
}

bool has_avoidant(int states, const std::array<const Rule *, 3> &rules, int n,
                  const std::vector<Face> &faces, const std::array<Bits, 256> &containing) {
    std::array<Bits, 8> reach{};
    Bits traps = rules[0]->invariant_faces & rules[1]->invariant_faces;
    if (n == 3)
        traps &= rules[2]->invariant_faces;
    // With no proper trap, the full space is minimal and covers every attractor.
    if (traps == 1u)
        return false;
    for (int x = 0; x < states; ++x) {
        reach[x] = (1u << x) | rules[0]->moves[x] | rules[1]->moves[x];
        if (n == 3)
            reach[x] |= rules[2]->moves[x];
    }
    for (int k = 0; k < states; ++k)
        for (int x = 0; x < states; ++x)
            if (reach[x] & (1u << k))
                reach[x] |= reach[k];

    for (int x = 0; x < states; ++x) {
        Bits component = reach[x];
        if (bit_count(component) < 2 || __builtin_ctz(component) != x)
            continue;
        bool terminal = true;
        for (Bits rest = component; rest; rest &= rest - 1)
            if (reach[__builtin_ctz(rest)] != component) {
                terminal = false;
                break;
            }
        if (!terminal)
            continue;
        bool covered = false;
        for (Bits f = traps & containing[component]; f; f &= f - 1) {
            if (!(traps & faces[__builtin_ctz(f)].proper_subfaces)) {
                covered = true;
                break;
            }
        }
        if (!covered)
            return true;
    }
    return false;
}

bool has_parity_pair(const std::array<int, 3> &masks, bool clamp) {
    for (int k = 0; k < 3; ++k) {
        int i = (k + 1) % 3, j = (k + 2) % 3;
        int fixed = (clamp && (masks[k] == 0 || masks[k] == 255)) ? masks[k] & 1 : -1;
        bool pair = true;
        for (int v : {i, j}) {
            int bias = -1;
            for (int x = 0; x < 8; ++x) {
                if (fixed >= 0 && ((x >> k) & 1) != fixed)
                    continue;
                int now = ((masks[v] >> x) ^ (x >> i) ^ (x >> j)) & 1;
                if (bias < 0)
                    bias = now;
                if (now != bias) {
                    pair = false;
                    break;
                }
            }
            if (!pair)
                break;
        }
        if (pair)
            return true;
    }
    return false;
}

void enumerate(int n, const std::string &prefix) {
    const int states = 1 << n, rule_count = 1 << states;
    auto faces = make_faces(n);
    std::array<Bits, 256> containing{};
    for (int comp = 1; comp < (1 << states); ++comp)
        for (std::size_t j = 0; j < faces.size(); ++j)
            if ((faces[j].states & comp) == static_cast<Bits>(comp))
                containing[comp] |= 1u << j;
    std::array<std::vector<Rule>, 3> table;
    for (int i = 0; i < n; ++i)
        for (int m = 0; m < rule_count; ++m)
            table[i].push_back(make_rule(n, i, m, faces));
    std::map<Signature, long long> counts;
    std::array<std::array<unsigned, 3>, 25> direct{};
    long long all = 0, irreducible = 0, total = 0;
    std::ofstream f(prefix + "/census-" + std::to_string(n) + ".csv");
    for (int a = 0; a < rule_count; ++a) {
        for (int b = 0; b < rule_count; ++b) {
            for (int c = 0; c < (n == 3 ? rule_count : 1); ++c) {
                std::array<const Rule *, 3> r{&table[0][a], &table[1][b],
                                              n == 3 ? &table[2][c] : nullptr};
                ++total;
                if (!has_avoidant(states, r, n, faces, containing))
                    continue;
                ++all;
                std::array<int, 3> support{r[0]->support, r[1]->support,
                                           n == 3 ? r[2]->support : 0};
                bool strong = strongly_connected(support, n);
                if (n == 3) {
                    auto &weights = direct[bit_count(a) + bit_count(b) + bit_count(c)];
                    ++weights[0];
                    weights[1] += strong || has_parity_pair({a, b, c}, false);
                    weights[2] += strong || has_parity_pair({a, b, c}, true);
                }
                if (!strong)
                    continue;
                ++irreducible;
                Signature sig;
                for (int j = 0; j < n; ++j)
                    sig.emplace_back(r[j]->arity, r[j]->ones);
                std::sort(sig.begin(), sig.end());
                ++counts[sig];
            }
        }
    }
    if (n == 3) {
        std::ofstream out(prefix + "/direct-three-node-weights.csv");
        out << "total_ones,all_avoiding,small_source,clamped_small_source\n";
        for (unsigned j = 0; j < direct.size(); ++j)
            out << j << "," << direct[j][0] << "," << direct[j][1] << "," << direct[j][2] << "\n";
    }
    f << "arity_and_ones,labeled_networks\n";
    for (const auto &[sig, count] : counts) {
        for (std::size_t j = 0; j < sig.size(); ++j) {
            if (j)
                f << "/";
            f << sig[j].first << "-" << sig[j].second;
        }
        f << "," << count << "\n";
    }
    std::cout << n << "," << total << "," << all << "," << irreducible << "\n";
}

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    std::cout << "nodes,total,any_avoidant,irreducible_avoidant\n";
    for (int n : {2, 3})
        enumerate(n, argv[1]);
}
