#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;

using W = uint64_t;
#ifndef SIDE
#define SIDE 4
#endif
constexpr int S = SIDE, P = S == 4 ? 24 : S == 3 ? 11 : 4, N = S == 4 ? 132 : S == 3 ? 20 : 5;
static_assert(S >= 2 && S <= 4);
int meet[N][N], joinL[N][N], cnt[N], upper[N], intervals[N][N];
vector<unsigned> masks;
unordered_map<unsigned, int> id;
vector<int> sub[N];
void init() {
    using T = array<int, 3>;
    vector<T> w;
    for (int i = 0; i < S; i++)
        for (int j = 0; j < S; j++)
            for (int k = 0; k < S; k++) {
                T x{i, j, k};
                if (x <= T{j, k, i} && x <= T{k, i, j})
                    w.push_back(x);
            }
    if (w.size() != P)
        abort();
    unsigned pre[P] = {};
    for (int i = 0; i < P; i++)
        for (int j = 0; j < P; j++) {
            auto x = w[i], y = w[j];
            for (int k = 0; k < 3; k++) {
                if (x[0] <= y[0] && x[1] <= y[1] && x[2] <= y[2])
                    pre[j] |= 1u << i;
                rotate(y.begin(), y.begin() + 1, y.end());
            }
        }
    masks.push_back(0);
    for (int i = 0; i < P; i++) {
        int n = masks.size();
        for (int j = 0; j < n; j++)
            if (!(pre[i] & ~(masks[j] | 1u << i)))
                masks.push_back(masks[j] | 1u << i);
    }
    if (masks.size() != N)
        abort();
    for (int i = 0; i < N; i++)
        id[masks[i]] = i;
    for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++) {
            meet[i][j] = id.at(masks[i] & masks[j]);
            joinL[i][j] = id.at(masks[i] | masks[j]);
            if (meet[i][j] == j) {
                sub[i].push_back(j);
                cnt[i]++;
                upper[j]++;
            }
        }
    }
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            for (int k : sub[j])
                if (meet[i][k] == i)
                    intervals[i][j]++;
}
#include <atomic>
#include <chrono>
#include <mutex>
#include <thread>
struct Signs {
    W active[3] = {}, negative[3] = {};
    void set(int t, int v) {
        if (v % 3 != 0)
            active[t / 64] |= W(1) << (t % 64);
        if (v % 3 == 2)
            negative[t / 64] |= W(1) << (t % 64);
    }
};
Signs factor[N][N], cap[N], domain[N];
int val[N][N][N];
void prepare() {
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++) {
            cap[i].set(j, cnt[meet[i][j]]);
            domain[i].set(j, meet[i][j] == j);
            for (int t = 0; t < N; t++) {
                val[i][j][t] = intervals[joinL[j][t]][i] % 9;
                factor[i][j].set(t, val[i][j][t]);
            }
        }
}
int dot(const Signs &a, const Signs &b, const Signs &c, const Signs &d, const Signs &e) {
    int r = 0;
    for (int i = 0; i < 3; i++) {
        W m = a.active[i] & b.active[i] & c.active[i] & d.active[i] & e.active[i];
        W f = a.negative[i] ^ b.negative[i] ^ c.negative[i] ^ d.negative[i];
        r += __builtin_popcountll(m) - 2 * __builtin_popcountll(m & f);
    }
    return r;
}
int multiplicity(int a, int b, int c, int d) {
    if (a == d)
        return 1;
    if (a == c || b == d)
        return 4;
    if (a == b && c == d)
        return 6;
    if (a == b || b == c || c == d)
        return 12;
    return 24;
}
int small(int a, int d, int outer) {
    // The first three singletons have equal slices.
    int i = meet[a][d], j = a;
    W total = 0;
    for (int u : sub[i])
        for (int v : sub[i]) {
            if (v > u)
                break;
            int x = val[i][u][v] * outer % 9;
            if (!x)
                continue;
            for (int w : sub[i]) {
                if (w > v)
                    break;
                int mult = u == w ? 1 : u == v || v == w ? 3 : 6;
                int y = x * val[i][u][w] * val[i][v][w] * mult % 9;
                if (!y)
                    continue;
                int lo = meet[meet[u][v]][w];
                W z = 0;
                for (int t : sub[j])
                    z += cnt[meet[lo][t]] * val[j][u][t] * val[j][v][t] * val[j][w][t];
                total += y * z;
            }
        }
    return total % 9;
}
// X=(a,b,c,d) are the singletons. The triple missing index i is Y_i.
// A pair at the other two indices lies between the union of those two
// Y slices and the intersection of its two X slices.
int calc(int a, int b, int c, int d) {
    int outer = multiplicity(a, b, c, d) * upper[joinL[joinL[a][b]][joinL[c][d]]] % 9;
    if (!outer)
        return 0;
    if (outer % 3) {
        if (b == d)
            return small(b, a, outer);
        return small(a, d, outer);
    }
    int ab = meet[a][b], ac = meet[a][c], ad = meet[a][d], bc = meet[b][c], bd = meet[b][d],
        cd = meet[c][d];
    int i = meet[b][cd], j = meet[a][cd], k = meet[ab][d], l = meet[ab][c];
    long long sum = 0;
    for (int u : sub[i]) {
        const auto &f = factor[bc][u];
        for (int v : sub[j]) {
            int x = val[cd][u][v] % 3;
            if (!x)
                continue;
            const auto &g = factor[ac][v];
            int lo = meet[u][v];
            for (int w : sub[k]) {
                int y = x * val[bd][u][w] * val[ad][v][w] % 3;
                if (!y)
                    continue;
                int z = dot(f, g, factor[ab][w], cap[meet[lo][w]], domain[l]);
                sum += y == 1 ? z : -z;
            }
        }
    }
    return ((sum % 3 + 3) * outer) % 9;
}
vector<pair<int, int>> tasks;
atomic<int> nextJob{0}, done{0};
int rows[N][N];
mutex lockOut;
auto start = chrono::steady_clock::now();
void work() {
    for (;;) {
        int id = nextJob++;
        if (id >= int(tasks.size()))
            break;
        auto [a, b] = tasks[id];
        int r = 0;
        for (int c = 0; c <= b; c++)
            for (int d = 0; d <= c; d++)
                r += calc(a, b, c, d);
        rows[a][b] = r % 9;
        int z = ++done;
        if (z % 1000 == 0 || z == 1) {
            lock_guard<mutex> hold(lockOut);
            cerr << chrono::duration<double>(chrono::steady_clock::now() - start).count() << "s "
                 << z << "/" << tasks.size() << endl;
        }
    }
}
int main(int argc, char **argv) {
    init();
    prepare();
    for (int a = N - 1; a >= 0; a--)
        for (int b = a; b >= 0; b--)
            tasks.emplace_back(a, b);
    int th = argc > 1 ? stoi(argv[1]) : 6;
    if (th < 1 || th > 32)
        return 3;
    vector<thread> workers;
    for (int i = 0; i < th; i++)
        workers.emplace_back(work);
    for (auto &t : workers)
        t.join();
    int r = 0;
    for (auto &row : rows)
        for (int x : row)
            r += x;
    cout << "Q9 x B4 mod 9 " << r % 9 << endl;
}
