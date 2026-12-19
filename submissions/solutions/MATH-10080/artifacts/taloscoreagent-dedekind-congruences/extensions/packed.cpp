// Independent enumeration by a list of ideals and the edges between them.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using U = unsigned __int128;
using W = uint64_t;
U bit(int i) { return U(1) << i; }
int low(U m) { return W(m) ? __builtin_ctzll(W(m)) : 64 + __builtin_ctzll(W(m >> 64)); }
struct Hash {
    size_t operator()(U x) const {
        W h = W(x) * 0x9e3779b97f4a7c15ULL + W(x >> 64);
        h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9ULL;
        return h ^ (h >> 31);
    }
};
U down[120], up[120], opposite[120], full;
vector<U> ideals, dual;
unordered_map<U, int, Hash> indexOf;
vector<pair<int, int>> edges[120];
void visit(U rest, U chosen, U maxima, U rev) {
    if (!rest) {
        int id = ideals.size();
        if (id >= 4000000 || !indexOf.emplace(chosen, id).second)
            throw runtime_error("ideal bound");
        ideals.push_back(chosen);
        dual.push_back(full ^ rev);
        // Exclude-first search visits every proper subideal earlier.
        for (U b = maxima; b; b &= b - 1) {
            int j = low(b);
            edges[j].emplace_back(indexOf.at(chosen ^ bit(j)), id);
        }
        return;
    }
    int i = low(rest);
    visit(rest & ~up[i], chosen, maxima, rev);
    U next = rest ^ bit(i);
    visit(next, chosen | bit(i), (maxima & ~down[i]) | bit(i), rev | opposite[i]);
}
int readposet() {
    int n;
    if (!(cin >> n) || n < 1 || n > 120)
        return 1;
    full = bit(n) - 1;

    for (int i = 0; i < n; i++) {
        int d, k;
        cin >> d >> k;
        if (!cin || d < 0 || d >= n || k < 0 || k > i)
            return 2;
        opposite[i] = bit(d);
        down[i] = bit(i);
        while (k--) {
            int j;
            cin >> j;
            if (!cin || j < 0 || j >= i)
                return 3;
            down[i] |= down[j];
        }
        for (U b = down[i]; b; b &= b - 1)
            up[low(b)] |= bit(i);
    }
    indexOf.reserve(4000000);
    visit(full, 0, 0, 0);
    return 0;
}
#include <atomic>
#include <chrono>
#include <mutex>
#include <thread>
using Clock = chrono::steady_clock;
vector<int> star;
vector<U> legal;
vector<W> ok;
int groups;
atomic<int> job{0}, done{0};
vector<W> result, check;
mutex io;
auto start = Clock::now();
double seconds() { return chrono::duration<double>(Clock::now() - start).count(); }
struct Worker {
    vector<W> f, w, ge;
    W contains[120];
    size_t idx = 0;
    void init(U rest, W sub, W super) {
        if (!rest) {
            f[idx] = sub;
            ge[idx] = super;
            w[idx] = super & ok[idx];
            ++idx;
            return;
        }
        int i = low(rest);
        init(rest & ~up[i], sub, super & ~contains[i]);
        init(rest ^ bit(i), sub & contains[i], super);
    }
    void transform(vector<W> &v) {
        for (auto &row : edges)
            for (auto [a, b] : row)
                v[b] ^= v[a];
    }
    void run() {
        f.resize(ideals.size());
        w.resize(f.size());
        ge.resize(f.size());
        for (;;) {
            int g = job++;
            if (g >= groups)
                break;
            fill(contains, contains + 120, 0);
            W valid = 0;
            for (int j = 0; j < 64 && 64 * g + j < int(legal.size()); j++) {
                valid |= W(1) << j;
                for (U b = legal[64 * g + j]; b; b &= b - 1)
                    contains[low(b)] |= W(1) << j;
            }
            idx = 0;
            init(full, valid, valid);
            if (idx != f.size())
                throw runtime_error("traversal");
            // The two columns initially test B ⊆ A and legal B ⊇ A.
            // After the transforms, w[B*] counts eligible centers.
            transform(f);
            transform(w);
            W a = 0, b = 0;
            for (size_t i = 0; i < f.size(); i++)
                a ^= ge[i] & w[star[i]];
            transform(f);
            for (size_t i = 0; i < f.size(); i++)
                b ^= f[i] & ge[i] & w[star[i]];
            result[g] = b;
            check[g] = a;
            int count = ++done;
            if (count % 500 == 0 || count == 1 || count == groups) {
                lock_guard<mutex> hold(io);
                cerr << seconds() << "s " << count << "/" << groups << endl;
            }
        }
    }
};
int main(int argc, char **argv) {
    int rc = readposet();
    if (rc)
        return rc;
    for (size_t i = 0; i < ideals.size(); i++) {
        star.push_back(indexOf.at(dual[i]));
        bool good = !(ideals[i] & ~dual[i]);
        ok.push_back(good ? ~W(0) : 0);
        if (good)
            legal.push_back(ideals[i]);
    }
    for (int i = 0; i < int(star.size()); i++)
        if (star[star[i]] != i)
            return 4;
    indexOf.clear();
    indexOf.rehash(0);
    groups = (legal.size() + 63) / 64;
    result.resize(groups);
    check.resize(groups);
    size_t numEdges = 0;
    for (auto &v : edges)
        numEdges += v.size();
    cerr << seconds() << "s " << ideals.size() << " ideals " << legal.size() << " legal "
         << numEdges << " edges" << endl;
    int threads = argc > 1 ? stoi(argv[1]) : 4;
    if (threads < 1 || threads > 32)
        return 5;
    vector<thread> jobs;
    for (int i = 0; i < threads; i++)
        jobs.emplace_back([]() { Worker().run(); });
    for (auto &t : jobs)
        t.join();
    int count = 0, test = 0;
    for (int i = 0; i < groups; i++) {
        count += __builtin_popcountll(result[i]);
        test += __builtin_popcountll(check[i]);
    }
    cout << ideals.size() << " ideals " << legal.size() << " legal " << test << " control " << count
         << " odd contributions " << (count % 2) << " parity" << endl;
}
