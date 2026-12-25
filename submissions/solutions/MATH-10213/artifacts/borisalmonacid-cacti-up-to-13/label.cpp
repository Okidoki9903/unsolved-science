// Search for graceful (t = 0,1 mod 4) or near-graceful (t = 2,3 mod 4) labellings of
// triangular cacti: local search with weights on repeated differences.
// Usage: label INPUT OUTPUT PART NUMBER_OF_PARTS
// Output: "index : l0 l1 ... l2t" (label of each vertex).
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

static uint64_t seed = 88172645463325252ULL;
static inline uint64_t rnd() { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; }

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    std::ifstream in(argv[1]);
    FILE *out = fopen(argv[2], "w");
    int part = atoi(argv[3]), parts = atoi(argv[4]);
    std::string line;
    for (int idx = 0; std::getline(in, line); idx++) {
        if (idx % parts != part) continue;
        std::istringstream ss(line);
        std::vector<std::pair<int, int>> E;
        std::string tok;
        while (ss >> tok) {
            int a, b, c;
            if (sscanf(tok.c_str(), "%d,%d,%d", &a, &b, &c) != 3) return 3;
            E.push_back({a, b}); E.push_back({a, c}); E.push_back({b, c});
        }
        int m = E.size(), t = m / 3, V = 2 * t + 1;
        bool near = (t % 4 == 2 || t % 4 == 3);
        int M = near ? m + 1 : m;  // labels in 0..M
        std::vector<std::vector<int>> adj(V);
        for (auto &e : E) { adj[e.first].push_back(e.second); adj[e.second].push_back(e.first); }
        // class of a difference: m+1 counts as m
        auto cls = [&](int x, int y) { int d = std::abs(x - y); return d > m ? m : d; };
        std::vector<int> lab(V), owner(M + 1), cnt(m + 1), w(m + 1);
        seed ^= 0x9E3779B97F4A7C15ULL * (idx + 1);
        bool found = false;
        while (!found) {  // random restarts
            std::vector<int> perm(M + 1);
            for (int i = 0; i <= M; i++) perm[i] = i;
            for (int i = M; i > 0; i--) std::swap(perm[i], perm[rnd() % (i + 1)]);
            std::fill(owner.begin(), owner.end(), -1);
            for (int v = 0; v < V; v++) { lab[v] = perm[v]; owner[perm[v]] = v; }
            std::fill(cnt.begin(), cnt.end(), 0);
            std::fill(w.begin(), w.end(), 1);
            int repeated = 0;
            for (auto &e : E) { int d = cls(lab[e.first], lab[e.second]); if (cnt[d]++ > 0) repeated++; }
            std::vector<std::vector<long>> tabu(V, std::vector<long>(M + 1, 0));
            for (long it = 0; it < 200000 && repeated; it++) {
                long best = 1L << 30; int bv = -1, bl = -1, ties = 0;
                // move vertex v to label L; if L is taken, swap
                auto apply = [&](int v, int L, long &delta) {
                    int u = owner[L], old = lab[v];
                    auto drop = [&](int d) { if (--cnt[d] > 0) { delta -= w[d]; repeated--; } };
                    auto put = [&](int d) { if (cnt[d]++ > 0) { delta += w[d]; repeated++; } };
                    for (int x : adj[v]) drop(cls(lab[v], lab[x]));
                    if (u >= 0) for (int x : adj[u]) if (x != v) drop(cls(lab[u], lab[x]));
                    lab[v] = L; owner[L] = v; owner[old] = u;
                    if (u >= 0) lab[u] = old;
                    for (int x : adj[v]) put(cls(lab[v], lab[x]));
                    if (u >= 0) for (int x : adj[u]) if (x != v) put(cls(lab[u], lab[x]));
                };
                for (int v = 0; v < V; v++) {
                    bool conflict = false;  // vertices in conflict, plus 1 in 8 of the others
                    for (int x : adj[v]) if (cnt[cls(lab[v], lab[x])] > 1) { conflict = true; break; }
                    if (!conflict && rnd() % 8) continue;
                    for (int L = 0; L <= M; L++) {
                        if (L == lab[v]) continue;
                        int old = lab[v];
                        long delta = 0, back = 0;
                        apply(v, L, delta);
                        apply(v, old, back);
                        if (tabu[v][L] > it) continue;
                        if (delta < best) { best = delta; bv = v; bl = L; ties = 1; }
                        else if (delta == best && rnd() % ++ties == 0) { bv = v; bl = L; }
                    }
                }
                if (bv < 0) continue;
                if (best >= 0) for (int d = 1; d <= m; d++) if (cnt[d] > 1) w[d]++;
                tabu[bv][lab[bv]] = it + 5 + rnd() % 10;
                long delta = 0;
                apply(bv, bl, delta);
            }
            found = repeated == 0;
        }
        fprintf(out, "%d :", idx);
        for (int v = 0; v < V; v++) fprintf(out, " %d", lab[v]);
        fprintf(out, "\n"); fflush(out);
    }
    fclose(out);
    return 0;
}
