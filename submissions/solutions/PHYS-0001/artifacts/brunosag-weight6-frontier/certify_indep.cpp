// Independent, zero-symmetry, OpenMP-parallel exact minimum-weight logical certifier
// for sparse CSS codes. Reads check and stabilizer adjacency lists directly (no group/symmetry info).
//
// Mathematical soundness:
// Every minimum-weight nontrivial logical x (H_check * x = 0 mod 2, x not in rowspace(H_stab))
// is a circuit of ker(H_check): no proper nonempty subset of supp(x) has zero syndrome.
// For every start qubit q0 in {0, ..., n-1}, every circuit x with min(supp(x)) = q0 and |x| <= wmax
// is reached by growing S from {q0} inside {q >= q0}: while S has a nonempty violated-check set V,
// pick any violated check c in V; x must contain at least one qubit q in c \ S (since |x cap c| is even
// and |S cap c| is odd). Branching over available q in c \ S and banning earlier siblings in later branches
// visits every such circuit uniquely. Pruning when |V| > max_qubit_degree * (wmax - |S|) is exact
// because adding one qubit flips at most max_qubit_degree checks.
#include <atomic>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <omp.h>

using namespace std;

struct Echelon {
    int nw, rank;
    vector<int> piv;
    vector<uint64_t> basis; // rank * nw

    void build(int n, int m, const int* rows, int stride) {
        nw = (n + 63) / 64;
        rank = 0;
        piv.clear();
        basis.clear();
        vector<uint64_t> v(nw);
        for (int r = 0; r < m; ++r) {
            fill(v.begin(), v.end(), 0ULL);
            for (int j = 0; j < stride; ++j) {
                int q = rows[r * stride + j];
                if (q >= 0) v[q >> 6] ^= (1ULL << (q & 63));
            }
            for (int i = 0; i < rank; ++i) {
                int p = piv[i];
                if ((v[p >> 6] >> (p & 63)) & 1ULL) {
                    const uint64_t* b = &basis[(size_t)i * nw];
                    for (int w = 0; w < nw; ++w) v[w] ^= b[w];
                }
            }
            int p = -1;
            for (int w = 0; w < nw; ++w) {
                if (v[w]) { p = w * 64 + __builtin_ctzll(v[w]); break; }
            }
            if (p >= 0) {
                piv.push_back(p);
                basis.insert(basis.end(), v.begin(), v.end());
                ++rank;
            }
        }
    }

    bool in_span(const int* S, int len, vector<uint64_t>& tmp) const {
        fill(tmp.begin(), tmp.end(), 0ULL);
        for (int i = 0; i < len; ++i) tmp[S[i] >> 6] ^= (1ULL << (S[i] & 63));
        for (int i = 0; i < rank; ++i) {
            int p = piv[i];
            if ((tmp[p >> 6] >> (p & 63)) & 1ULL) {
                const uint64_t* b = &basis[(size_t)i * nw];
                for (int w = 0; w < nw; ++w) tmp[w] ^= b[w];
            }
        }
        for (int w = 0; w < nw; ++w) if (tmp[w]) return false;
        return true;
    }
};

extern "C" int exact_min_logical_nosym(
    int n, int mc, const int* chk_in, int cw,
    int ms, const int* stab_in, int sw,
    int wmax, int* witness_out, int64_t* nodes_out
) {
    vector<vector<int>> chk_q(mc), q_chk(n);
    for (int r = 0; r < mc; ++r) {
        for (int j = 0; j < cw; ++j) {
            int q = chk_in[r * cw + j];
            if (q >= 0) {
                chk_q[r].push_back(q);
                q_chk[q].push_back(r);
            }
        }
    }
    int cmax = 0;
    for (int q = 0; q < n; ++q) cmax = max(cmax, (int)q_chk[q].size());

    Echelon ech;
    ech.build(n, ms, stab_in, sw);

    atomic<int> global_limit(wmax);
    atomic<int> best_w(0);
    atomic<int64_t> total_nodes(0);
    vector<int> best_wit;

    #pragma omp parallel
    {
        vector<uint8_t> inS(n, 0);
        vector<int> banned(n, 0);
        vector<uint8_t> par(mc, 0);
        vector<int> ulist(mc + 1), upos(mc + 1, -1);
        vector<int> S(wmax + 2);
        vector<uint64_t> tmp(ech.nw, 0);
        int nunsat = 0;
        int64_t local_nodes = 0;

        auto flipq = [&](int q) {
            for (int ch : q_chk[q]) {
                if (par[ch]) {
                    par[ch] = 0;
                    int pos = upos[ch];
                    int last = ulist[--nunsat];
                    ulist[pos] = last;
                    upos[last] = pos;
                } else {
                    par[ch] = 1;
                    upos[ch] = nunsat;
                    ulist[nunsat++] = ch;
                }
            }
        };

        auto dfs = [&](auto&& self, int w) -> void {
            ++local_nodes;
            if (nunsat == 0) {
                if (!ech.in_span(S.data(), w, tmp)) {
                    #pragma omp critical
                    {
                        int cur = best_w.load();
                        if (cur == 0 || w < cur) {
                            best_w.store(w);
                            best_wit.assign(S.begin(), S.begin() + w);
                            global_limit.store(w - 1);
                        }
                    }
                }
                return;
            }
            int lim = global_limit.load(memory_order_relaxed);
            int rem = lim - w;
            if (rem <= 0 || nunsat > cmax * rem) return;

            int bestc = -1, bestn = 999;
            for (int i = 0; i < nunsat; ++i) {
                int ch = ulist[i];
                int na = 0;
                for (int q : chk_q[ch]) if (!inS[q] && !banned[q]) ++na;
                if (na < bestn) {
                    bestn = na;
                    bestc = ch;
                    if (na == 0) return;
                }
            }
            int av[16];
            int na = 0;
            for (int q : chk_q[bestc]) if (!inS[q] && !banned[q]) av[na++] = q;
            for (int i = 0; i < na; ++i) {
                int q = av[i];
                inS[q] = 1;
                S[w] = q;
                flipq(q);
                self(self, w + 1);
                flipq(q);
                inS[q] = 0;
                banned[q]++;
            }
            for (int i = 0; i < na; ++i) banned[av[i]]--;
        };

        #pragma omp for schedule(dynamic, 1)
        for (int q0 = 0; q0 < n; ++q0) {
            if (global_limit.load(memory_order_relaxed) < 1) continue;
            if (q_chk[q0].empty()) {
                S[0] = q0;
                if (!ech.in_span(S.data(), 1, tmp)) {
                    #pragma omp critical
                    {
                        best_w.store(1);
                        best_wit = {q0};
                        global_limit.store(0);
                    }
                }
                continue;
            }
            for (int q = 0; q < n; ++q) banned[q] = (q < q0) ? 1 : 0;
            inS[q0] = 1;
            S[0] = q0;
            flipq(q0);
            dfs(dfs, 1);
            flipq(q0);
            inS[q0] = 0;
        }
        total_nodes.fetch_add(local_nodes);
    }

    *nodes_out = total_nodes.load();
    int bw = best_w.load();
    if (bw > 0 && witness_out) {
        sort(best_wit.begin(), best_wit.end());
        for (int i = 0; i < bw; ++i) witness_out[i] = best_wit[i];
    }
    return bw;
}
