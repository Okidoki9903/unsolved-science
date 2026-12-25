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
#ifdef WIDE_CHAINS
using Cell = U;
#else
using Cell = W;
#endif
string dec(U v) {
    string s;
    do {
        s += char('0' + v % 10);
        v /= 10;
    } while (v);
    reverse(s.begin(), s.end());
    return s;
}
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
    if (size > 4294967295ULL)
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
            if (~dst[i] < src[i])
                throw overflow_error("sum");
            dst[i] += src[i];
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
U required, center;
void restrictSlice(int id, Cell *v, U chosen, int stage) {
    if (!id) {
        if (stage == 1 ? ((chosen & center) || (chosen & required) != required)
                       : !(chosen & center))
            *v = 0;
        return;
    }
    auto nd = nodes[id];
    restrictSlice(nd.left, v, chosen, stage);
    restrictSlice(nd.right, v + nodes[nd.left].size, chosen | (U(1) << nd.root), stage);
}
int main(int argc, char **argv) {
    string key;
    int n;
    while (cin >> key >> n) {
        if (n > 127)
            return 2;
        for (int i = 0; i < n; i++)
            above[i] = U(1) << i;
        vector<vector<int>> pred(n);
        for (int i = 0; i < n; i++) {
            int k;
            cin >> k;
            while (k--) {
                int j;
                cin >> j;
                if (j >= i || j < 0)
                    return 3;
                pred[i].push_back(j);
            }
        }
        for (int i = n - 1; i >= 0; i--)
            for (int j : pred[i])
                above[j] |= above[i];
        nodes.clear();
        indexOf.clear();
        nodes.push_back({128, 0, 0, 1});
        auto start = chrono::steady_clock::now();
        int root = build((U(1) << n) - 1);
        W count = nodes[root].size;
        int length = argc > 1 ? atoi(argv[1]) : 3;
        if (length < 2 || length > 5)
            return 4;
        bool split = (key == "split");
        if (split) {
            if (n != 81 || length != 3)
                return 5;
            center = U(1) << 40;
            required = 0;
            for (int i = 0; i < n; i++)
                if (i != 40 && (above[i] & center))
                    required |= U(1) << i;
        }
        cerr << key << " " << count << " ideals, " << nodes.size() << " nodes, chain " << length
             << endl;
        vector<Cell> v(count, 1);
        for (int step = 1; step < length; step++) {
            zeta(root, v.data());
            if (split)
                restrictSlice(root, v.data(), 0, step);
        }
        U sum = 0;
        for (U x : v) {
            if (~sum < x)
                throw overflow_error("total");
            sum += x;
        }
        cout << key << " " << n * length << " " << dec(sum) << " " << count << " "
             << chrono::duration<double>(chrono::steady_clock::now() - start).count() << endl;
    }
}
