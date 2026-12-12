// Independent integer count, using a traversal of four labeled chain coordinates.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <mutex>
#include <stdexcept>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;
using W = uint64_t;
using U = unsigned __int128;
using Tuple = array<int, 4>;
U bit(int i) { return U(1) << i; }
int low(U v) { return W(v) ? __builtin_ctzll(W(v)) : 64 + __builtin_ctzll(W(v >> 64)); }
Tuple canon(Tuple x) {
    Tuple best = x;
    for (int k = 0; k < 8; k++) {
        Tuple y = x;
        if (k & 1)
            swap(y[0], y[1]);
        if (k & 2)
            swap(y[2], y[3]);
        if (k & 4)
            rotate(y.begin(), y.begin() + 2, y.end());
        best = min(y, best);
    }
    return best;
}
struct Hash {
    size_t operator()(U v) const {
        W a = W(v) ^ W(v >> 64) * 0x9e3779b97f4a7c15ULL;
        a = (a ^ (a >> 31)) * 0xbf58476d1ce4e5b9ULL;
        return a ^ (a >> 29);
    }
};
int n;
U up[120], d[120], full;
void init(int s) {
    map<Tuple, int> idx;
    vector<Tuple> words;
    for (int i = 0; i < s * s * s * s; i++) {
        int t = i;
        Tuple x;
        for (int &v : x) {
            v = t % s;
            t /= s;
        }
        words.push_back(x);
        idx[canon(x)] = 0;
    }
    for (auto &p : idx)
        p.second = n++;
    full = bit(n) - 1;
    for (Tuple x : words) {
        int j = idx.at(canon(x));
        up[j] |= bit(j);
        for (int i = 0; i < 4; i++)
            if (x[i]) {
                auto y = x;
                y[i]--;
                int a = idx.at(canon(y));
                if (a >= j)
                    throw runtime_error("order");
                up[a] |= bit(j);
            }
        for (int &v : x)
            v = s - 1 - v;
        d[j] = bit(idx.at(canon(x)));
    }
    for (int j = n - 1; j >= 0; j--)
        for (int i = 0; i < j; i++)
            if (up[i] & bit(j))
                up[i] |= up[j];
}
struct Node {
    int i, l, r, len;
};
vector<Node> nodes = {{128, 0, 0, 1}};
unordered_map<U, int, Hash> ids;
int build(U v) {
    if (!v)
        return 0;
    auto it = ids.find(v);
    if (it != ids.end())
        return it->second;
    int i = low(v), l = build(v & ~up[i]), r = build(v ^ bit(i));
    int k = nodes.size();
    nodes.push_back({i, l, r, nodes[l].len + nodes[r].len});
    ids[v] = k;
    return k;
}
vector<U> ideals;
struct Center {
    U m;
    int star;
};
vector<Center> centers;
int root;
int rankOf(U x) {
    int v = root, id = 0;
    while (v) {
        Node a = nodes[v];
        if (x & bit(a.i)) {
            id += nodes[a.l].len;
            v = a.r;
            x ^= bit(a.i);
        } else
            v = a.l;
    }
    if (x)
        throw runtime_error("not an ideal");
    return id;
}
void listAll(int v, U m, U rev) {
    if (!v) {
        ideals.push_back(m);
        if (!(rev & m))
            centers.push_back({m, rankOf(full ^ rev)});
        return;
    }
    auto a = nodes[v];
    listAll(a.l, m, rev);
    listAll(a.r, m | bit(a.i), rev | d[a.i]);
}
// Compile the recursive subset sum into contiguous runs.
struct Run {
    int a, b, len;
};
vector<Run> ops;
void scatter(int l, int r, int x, int y) {
    while (l != r && nodes[l].i != nodes[r].i)
        r = nodes[r].l;
    if (l == r) {
        if (!ops.empty() && ops.back().a + ops.back().len == x &&
            ops.back().b + ops.back().len == y)
            ops.back().len += nodes[l].len;
        else
            ops.push_back({x, y, nodes[l].len});
        return;
    }
    auto a = nodes[l], b = nodes[r];
    scatter(a.l, b.l, x, y);
    scatter(a.r, b.r, x + nodes[a.l].len, y + nodes[b.l].len);
}
void compile(int v, int k) {
    if (!v)
        return;
    auto a = nodes[v];
    int t = k + nodes[a.l].len;
    scatter(a.l, a.r, k, t);
    compile(a.l, k);
    compile(a.r, t);
}
void sum(W *v) {
    for (auto x : ops) {
        auto a = v + x.a, b = v + x.b;
        for (int i = 0; i < x.len; i++)
            b[i] += a[i];
    }
}
string dec(U x) {
    string s;
    do {
        s += char('0' + x % 10);
        x /= 10;
    } while (x);
    reverse(s.begin(), s.end());
    return s;
}
atomic<int> pending{0}, done{0};
mutex io;
vector<U> totals;
int endAt;
auto start = chrono::steady_clock::now();
double elapsed() { return chrono::duration<double>(chrono::steady_clock::now() - start).count(); }
void compute() {
    vector<W> a(ideals.size());
    while (true) {
        int id = pending++;
        if (id >= endAt)
            break;
        U h = centers[id].m;
        for (size_t i = 0; i < a.size(); i++)
            a[i] = !(ideals[i] & ~h);
        // Two subset sums count the lower and upper extensions of A.
        sum(a.data());
        sum(a.data());
        for (size_t i = 0; i < a.size(); i++)
            if (h & ~ideals[i])
                a[i] = 0;
        sum(a.data());
        // A third sum over B gives the answer for each fixed center.
        U t = 0;
        for (auto c : centers)
            if (!(h & ~c.m))
                t += a[c.star];
        totals[id] = t;
        int k = ++done;
        if (k % 10000 == 0 || k == 100 || k == endAt) {
            lock_guard<mutex> guard(io);
            cerr << elapsed() << "s " << k << "/" << endAt << endl;
        }
    }
}
int main(int argc, char **argv) {
    int s = argc > 1 ? stoi(argv[1]) : 5, th = argc > 2 ? stoi(argv[2]) : 4;
    if (s < 1 || s > 5 || th < 1 || th > 32)
        return 2;
    init(s);
    root = build(full);
    listAll(root, 0, 0);
    compile(root, 0);
    vector<W> z(ideals.size(), 1);
    sum(z.data());
    U pairs = 0;
    for (auto x : z)
        pairs += x;
    if (pairs * ideals.size() > UINT64_MAX)
        throw runtime_error("overflow bound");
    endAt = centers.size();

    cerr << elapsed() << "s " << ideals.size() << " ideals " << centers.size() << " centers "
         << ops.size() << " runs " << dec(pairs) << " pairs" << endl;
    totals.resize(endAt);
    vector<thread> pool;
    for (int i = 0; i < th; i++)
        pool.emplace_back(compute);
    for (auto &t : pool)
        t.join();
    int odd = 0;
    U count = 0;
    for (U t : totals) {
        count += t;
        odd += int(t & 1);
    }
    cout << endAt << " of " << centers.size() << " centers " << odd << " odd " << dec(count)
         << " total" << endl;
}
