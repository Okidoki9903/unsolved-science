// Count ideals of P times the quotient of seven bits by a cyclic shift.
#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>
using namespace std;
using W = uint64_t;
using U = unsigned __int128;
string dec(U v) {
    string s;
    do {
        s += char('0' + v % 10);
        v /= 10;
    } while (v);
    reverse(s.begin(), s.end());
    return s;
}
int n, k, nt;
int meet[101][101], star[101], pid[101][101], tid[101][101][101];
vector<pair<int, int>> edge;
vector<W> f;
int tri(int a, int b, int c) { return (a * k + b) * k + c; }
void zeta(vector<W> &v, int axes) {
    int stride = 1;
    for (int r = 0; r < axes; r++) {
        for (int start = 0; start < (int)v.size(); start += stride * k)
            for (auto [i, j] : edge) {
                W *x = &v[start + i * stride], *y = &v[start + j * stride];
                for (int l = 0; l < stride; l++)
                    y[l] += x[l];
            }
        stride *= k;
    }
}
W weight(int a, int b, int c, int t) {
    return f[tri(meet[t][meet[b][c]], meet[t][meet[a][c]], meet[t][meet[a][b]])];
}
template <class F> void distribute(int count, F body) {
    atomic<int> next{0};
    vector<thread> pool;
    for (int j = 0; j < nt; j++)
        pool.emplace_back([&, j] {
            for (;;) {
                int i = next++;
                if (i >= count)
                    break;
                body(i, j);
            }
        });
    for (auto &t : pool)
        t.join();
}
void solve() {
    int rev[20], down[20] = {};
    assert(1 <= n && n <= 20);
    for (int i = 0; i < n; i++) {
        int h;
        cin >> rev[i] >> h;
        assert(cin && h >= 0 && h <= i && 0 <= rev[i] && rev[i] < n);
        while (h--) {
            int j;
            cin >> j;
            assert(0 <= j && j < i);
            down[i] |= 1 << j;
        }
    }
    vector<int> m, idx(1 << n, -1);
    for (int x = 0; x < (1 << n); x++) {
        bool good = true;
        for (int j = 0; j < n; j++)
            if ((x >> j & 1) && (x & down[j]) != down[j]) {
                good = false;
                break;
            }
        if (good) {
            idx[x] = m.size();
            m.push_back(x);
        }
    }
    k = m.size();
    assert(k <= 101);
    edge.clear();
    for (int j = 0; j < n; j++)
        for (int i = 0; i < k; i++)
            if (m[i] >> j & 1) {
                int p = idx[m[i] ^ (1 << j)];
                if (p >= 0)
                    edge.emplace_back(p, i);
            }
    for (int i = 0; i < k; i++) {
        int x = (1 << n) - 1;
        for (int j = 0; j < n; j++)
            if (m[i] >> j & 1)
                x ^= 1 << rev[j];
        star[i] = idx[x];
        assert(star[i] >= 0);
        for (int j = 0; j < k; j++)
            meet[i][j] = idx[m[i] & m[j]];
    }
    vector<W> w(k, 1);
    zeta(w, 1);
    zeta(w, 1);
    f.resize(k * k * k);
    vector<pair<int, int>> pairs;
    struct Triple {
        int a, b, c;
    };
    vector<Triple> triples;
    for (int a = 0; a < k; a++)
        for (int b = 0; b <= a; b++) {
            pid[a][b] = pid[b][a] = pairs.size();
            pairs.emplace_back(a, b);
            for (int c = 0; c <= b; c++) {
                tid[a][b][c] = tid[a][c][b] = tid[b][a][c] = tid[b][c][a] = tid[c][a][b] =
                    tid[c][b][a] = triples.size();
                triples.push_back({a, b, c});
            }
        }
    for (int a = 0; a < k; a++)
        for (int b = 0; b < k; b++)
            for (int c = 0; c < k; c++)
                f[tri(a, b, c)] = w[meet[a][meet[b][c]]];
    zeta(f, 3);
    // Transform the triple first. Only the meet of the last two arguments matters.
    vector<W> middle(triples.size() * k);
    distribute(k, [&](int t, int) {
        vector<W> v(k * k * k);
        for (int a = 0; a < k; a++)
            for (int b = 0; b < k; b++)
                for (int c = 0; c < k; c++)
                    v[tri(a, b, c)] = weight(a, b, c, t);
        zeta(v, 3);
        int row = 0;
        for (auto [a, b, c] : triples)
            middle[(row++) * k + t] = v[tri(a, b, c)];
    });
    U limit = 0;
    for (int i = 0; i < k; i++)
        for (int j = 0; j < k; j++)
            limit += middle[(triples.size() - 1) * k + meet[i][j]];
    cout << "points " << n << " ideals " << k << " oneSide " << dec(limit) << endl;
    assert(limit <= ~W(0));
    size_t cols = pairs.size();
    // Transform the remaining pair, retaining one entry per pair of multisets.
    vector<W> table(triples.size() * cols);
    distribute(triples.size(), [&](int r, int) {
        vector<W> v(k * k);
        for (int i = 0; i < k; i++)
            for (int j = 0; j < k; j++)
                v[i * k + j] = middle[r * k + meet[i][j]];
        zeta(v, 2);
        assert(v.back() <= limit);
        size_t pos = r * cols;
        for (auto [i, j] : pairs)
            table[pos++] = v[i * k + j];
    });
    // Restore the multiplicities of labelled assignments at the cut.
    vector<U> sums(nt);
    distribute(triples.size(), [&](int r, int thread) {
        auto [a, b, c] = triples[r];
        int abc = meet[a][meet[b][c]];
        W mult = a == c ? 1 : (a == b || b == c ? 3 : 6);
        U sum = 0;
        W bottom[101];
        for (int i = 0; i < k; i++)
            bottom[i] = weight(star[a], star[b], star[c], i);
        for (auto [i, j] : pairs) {
            int t = meet[i][j], t2 = meet[star[i]][star[j]];
            int row = tid[meet[a][t]][meet[b][t]][meet[c][t]];
            int col = pid[meet[abc][i]][meet[abc][j]];
            sum += U(bottom[t2]) * table[row * cols + col] * (i == j ? 1 : 2);
        }
        sums[thread] += sum * mult;
    });
    U total = 0;
    for (U v : sums)
        total += v;
    assert(total <= limit * limit);
    cout << "total " << dec(total) << " mod7 " << int(total % 7) << endl;
}
int main(int argc, char **argv) {
    nt = argc > 1 ? stoi(argv[1]) : 4;
    assert(nt >= 1 && nt <= 32);
    while (cin >> n)
        solve();
}
