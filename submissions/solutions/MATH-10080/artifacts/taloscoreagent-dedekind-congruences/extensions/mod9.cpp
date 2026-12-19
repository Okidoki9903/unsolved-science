// Subset sums on the lattice of ideals, with contiguous storage for each subtree.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U = unsigned __int128;
using W = uint64_t;
using Cell = uint8_t;
int first(U x) { return W(x) ? __builtin_ctzll(W(x)) : 64 + __builtin_ctzll(W(x >> 64)); }
struct Hash {
    size_t operator()(U x) const {
        W h = (W(x) ^ W(x >> 64) * 0x9e3779b97f4a7c15ULL);
        h = (h ^ (h >> 27)) * 0xbf58476d1ce4e5b9ULL;
        return h ^ (h >> 32);
    }
};
struct Node {
    int root, left, right;
    W size;
};
vector<Node> nodes;
unordered_map<U, int, Hash> indexOf;
U above[128];
int build(U m) {
    if (!m)
        return 0;
    auto it = indexOf.find(m);
    if (it != indexOf.end())
        return it->second;
    int i = first(m), a = build(m & ~above[i]), b = build(m ^ (U(1) << i));
    W size = nodes[a].size + nodes[b].size;
    if (size > 7000000000ULL)
        throw runtime_error("too many ideals");
    int id = nodes.size();
    nodes.push_back({i, a, b, size});
    indexOf[m] = id;
    return id;
}
void scatter(int a, int b, const Cell *src, Cell *dst) {
    while (a != b && nodes[a].root != nodes[b].root)
        b = nodes[b].left;
    if (a == b) {
        for (W i = 0; i < nodes[a].size; i++) {
            int t = dst[i] + src[i];
            dst[i] = t >= 9 ? t - 9 : t;
        }
        return;
    }
    auto x = nodes[a], y = nodes[b];
    scatter(x.left, y.left, src, dst);
    scatter(x.right, y.right, src + nodes[x.left].size, dst + nodes[y.left].size);
}
void zeta(int id, Cell *v) {
    if (!id)
        return;
    auto node = nodes[id];
    Cell *right = v + nodes[node.left].size;
    scatter(node.left, node.right, v, right);
    zeta(node.left, v);
    zeta(node.right, right);
}
#include <array>
#include <atomic>
#include <thread>
using Clock = chrono::steady_clock;
auto start = Clock::now();
double sec() { return chrono::duration<double>(Clock::now() - start).count(); }
int root;
W bit(int i) { return W(1) << i; }
W perm[64], dual[64];
vector<W> masks, rots, stars;
vector<int> id4(70 * 70 * 70 * 70, -1);
int code[65536], base[4] = {1, 70, 4900, 343000};
int wordID(W x) {
    int key = 0;
    for (int i = 0; i < 4; i++) {
        int v = code[(x >> (16 * i)) & 65535];
        if (v < 0)
            throw runtime_error("bad plane");
        key += base[i] * v;
    }
    if (id4[key] < 0)
        throw runtime_error("bad cube");
    return id4[key];
}
void list(int id, W m, W r, W t) {
    if (!id) {
        masks.push_back(m);
        rots.push_back(r);
        stars.push_back(~t);
        return;
    }
    auto a = nodes[id];
    list(a.left, m, r, t);
    list(a.right, m | bit(a.root), r | perm[a.root], t | dual[a.root]);
}
void setup() {
    for (int i = 0; i < 128; i++) {
        above[i] = U(1) << i;
        for (int j = 0; j < i; j++) {
            bool le = true;
            for (int d : {1, 4, 16, 64})
                if (j / d % 4 > i / d % 4)
                    le = false;
            if (le)
                above[j] |= U(1) << i;
        }
        if (i < 64) {
            perm[i] = bit(i / 4 + 16 * (i % 4));
            dual[i] = bit(63 - i);
        }
    }
    for (int i = 0; i < 65536; i++)
        code[i] = -1;
    int rank = 0;
    for (int i = 0; i < 65536; i++) {
        bool ok = true;
        for (int j = 0; j < 16; j++)
            if ((i >> j & 1) && ((j % 4 && !(i >> (j - 1) & 1)) || (j >= 4 && !(i >> (j - 4) & 1))))
                ok = false;
        if (ok)
            code[i] = rank++;
    }
    if (rank != 70)
        throw runtime_error("plane");
    nodes.push_back({128, 0, 0, 1});
    U lower = U(~W(0));
    list(build(lower), 0, 0, 0);
    if (masks.size() != 232848)
        throw runtime_error("cube");
    for (int i = 0; i < int(masks.size()); i++) {
        int key = 0;
        for (int j = 0; j < 4; j++)
            key += base[j] * code[(masks[i] >> (16 * j)) & 65535];
        id4[key] = i;
    }
    root = build(~U(0));
    if (nodes[root].size != 6188212000ULL)
        throw runtime_error("state count");
    cerr << sec() << "s " << nodes[root].size << " ideals " << nodes.size() << " states" << endl;
}
int chain() {
    setup();
    vector<Cell> v(nodes[root].size, 1);
    for (int i = 1; i <= 3; i++) {
        zeta(root, v.data());
        W r = 0;
        for (auto x : v)
            r += x;
        if (i == 3)
            cout << r % 9 << endl;
        cerr << sec() << "s length " << i + 1 << " mod9 " << r % 9 << endl;
    }
    return 0;
}
constexpr int N = 232848;
vector<int> inv, core(N), starcore(N), overlap(N), suffix(N);
vector<vector<int>> bucket(N);
vector<W> offset(N);
int ways[132][132];
void split(int id, W m, W start) {
    if (!id || nodes[id].root >= 64) {
        int i = wordID(m);
        suffix[i] = id;
        offset[i] = start;
        return;
    }
    auto a = nodes[id];
    split(a.left, m, start);
    split(a.right, m | bit(a.root), start + nodes[a.left].size);
}
template <class F> inline void each(int id, W m, F &f) {
    if (!id) {
        f(wordID(m));
        return;
    }
    auto a = nodes[id];
    each(a.left, m, f);
    each(a.right, m | bit(a.root - 64), f);
}
template <class F> void parallel(F f) {
    atomic<int> next{0};
    vector<thread> tasks;
    for (int j = 0; j < 6; j++)
        tasks.emplace_back([&]() {
            vector<uint8_t> temp(N, 255);
            while (true) {
                int i = next++;
                if (i >= N)
                    break;
                f(i, temp);
            }
        });
    for (auto &t : tasks)
        t.join();
}
int mixed() {
    setup();
    split(root, 0, 0);
    vector<int> iid(N, -1);
    for (int i = 0; i < N; i++)
        if (masks[i] == rots[i]) {
            iid[i] = inv.size();
            inv.push_back(i);
        }
    if (inv.size() != 132)
        throw runtime_error("invariant ideals");
    vector<pair<W, W>> small;
    for (int x : inv)
        for (int y : inv)
            if (!(masks[y] & ~masks[x]))
                small.emplace_back(masks[x], masks[y]);
    if (small.size() != 6526)
        throw runtime_error("pair");
    for (int a = 0; a < 132; a++)
        for (int b = 0; b < 132; b++) {
            int k = 0;
            for (auto [x, y] : small)
                if (!(x & ~masks[inv[a]]) && !(y & ~masks[inv[b]]))
                    k++;
            ways[a][b] = k % 9;
        }
    for (int i = 0; i < N; i++) {
        if (i && offset[i] != offset[i - 1] + nodes[suffix[i - 1]].size)
            throw runtime_error("row");
        int j = wordID(rots[i]);
        overlap[i] = wordID(masks[i] & rots[i]);
        core[i] = iid[wordID(masks[i] & rots[i] & rots[j])];
        if (core[i] < 0 || overlap[i] < 0)
            throw runtime_error("core");
        bucket[overlap[i]].push_back(i);
    }
    for (int i = 0; i < N; i++)
        starcore[i] = core[wordID(stars[i])];
    // Remove the free bit for two n=12 controls, both using the same
    // cube, rotations and subset-sum transform as the full calculation.
    int subroot = build(U(~W(0)));
    vector<Cell> control(N, 1);
    for (int i = 0; i < 3; i++)
        zeta(subroot, control.data());
    W total = 0;
    for (auto x : control)
        total += x;
    if (total % 9 != 75241806496951632ULL % 9)
        throw runtime_error("chain control");
    int weight[132] = {};
    for (int i = 0; i < 132; i++)
        for (int j : inv)
            if (!(masks[j] & ~masks[inv[i]]))
                weight[i]++;
    for (int i = 0; i < N; i++)
        control[i] = weight[core[i]] % 9;
    zeta(subroot, control.data());
    total = 0;
    for (int i = 0; i < N; i++)
        total += control[overlap[i]] * weight[starcore[i]];
    if (total % 9 != 578836977384ULL % 9)
        throw runtime_error("mixed control");
    vector<Cell> v(nodes[root].size);
    parallel([&](int i, auto &) {
        W k = offset[i];
        auto add = [&](int j) { v[k++] = ways[core[i]][core[j]]; };
        each(suffix[i], 0, add);
        if (k != offset[i] + nodes[suffix[i]].size)
            throw runtime_error("size");
    });
    cerr << sec() << "s filled" << endl;
    zeta(root, v.data());
    cerr << sec() << "s transformed" << endl;
    vector<W> results(N);
    parallel([&](int t, auto &tmp) {
        if (bucket[t].empty())
            return;
        W k = offset[t];
        auto put = [&](int j) { tmp[j] = v[k++]; };
        each(suffix[t], 0, put);
        W sum = 0;
        for (int i : bucket[t]) {
            auto get = [&](int j) {
                int x = tmp[overlap[j]];
                if (x > 8)
                    throw runtime_error("missing lookup");
                sum += x * ways[starcore[j]][starcore[i]];
            };
            each(suffix[i], 0, get);
        }
        results[t] = sum;
        auto clear = [&](int j) { tmp[j] = 255; };
        each(suffix[t], 0, clear);
    });
    W out = 0;
    for (auto x : results)
        out += x;
    cout << out % 9 << endl;
    cerr << sec() << "s mixed mod 9 " << out % 9 << endl;
    return 0;
}
int main(int argc, char **argv) { return argc > 1 ? mixed() : chain(); }
