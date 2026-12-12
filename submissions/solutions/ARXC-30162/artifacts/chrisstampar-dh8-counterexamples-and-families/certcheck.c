/* certcheck.c: check a DH8 counterexample certificate with no libraries (plain C, schoolbook GF(3)[x]).
 *
 *   certcheck < cert.txt      cert.txt = "m E sign" then the m+1 coefficients of f, low degree first
 *                             (sign = +1 for Q2: (x+1)^E + x^E + 1,  -1 for Q3: (x+1)^E - x^E - 1)
 * Checks, for prime m:
 *   1. deg f = m;
 *   2. f divides P:   (x+1)^E mod f  ==  -sign*(x^E + 1) mod f;
 *   3. f irreducible (Rabin for prime m): x^(3^m) == x mod f, and f has no root in GF(3).
 * Then every root of f lies in GF(3^m) minus GF(3) and solves Q2/Q3, so for prime m >= 5 the code
 * C(1,e) with e = 3^h + 13 (h as in the certificate) is not optimal by Ding-Helleseth Theorem 4.1.
 * Reduction uses uint16 lazy accumulation: each slot gets at most 2(m+1) added before it is reduced.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int m;
static uint8_t *f;          /* monic, degree m */
static uint8_t *row[3];     /* row[c][i] = c*(3 - f[i]) mod 3, for i < m */
static uint16_t *acc;       /* scratch, length 3m */

/* r (len m) = a (len la, values 0..2) mod f */
static void reduce(const uint16_t *a_in, int la, uint8_t *r) {
    memcpy(acc, a_in, la * sizeof(uint16_t));
    for (int top = la - 1; top >= m; top--) {
        int c = acc[top] % 3;
        acc[top] = 0;
        if (!c) continue;
        int sh = top - m;
        const uint8_t *rw = row[c];
        uint16_t *dst = acc + sh;
        for (int i = 0; i < m; i++) dst[i] += rw[i];
    }
    for (int i = 0; i < m; i++) r[i] = acc[i] % 3;
}

static uint16_t *prod;
static void mulmod(const uint8_t *a, const uint8_t *b, uint8_t *r) {
    memset(prod, 0, (2 * m) * sizeof(uint16_t));
    for (int i = 0; i < m; i++) {
        if (!a[i]) continue;
        uint16_t ai = a[i];
        uint16_t *dst = prod + i;
        for (int j = 0; j < m; j++) dst[j] += ai * b[j];   /* <= 4m < 65536 for m < 16384 */
        if ((i & 2047) == 2047) for (int k = 0; k < 2 * m; k++) prod[k] %= 3;
    }
    for (int k = 0; k < 2 * m; k++) prod[k] %= 3;
    reduce(prod, 2 * m - 1, r);
}

static void powmod(const uint8_t *base, long long e, uint8_t *r) {
    uint8_t *b = malloc(m), *t = malloc(m);
    memcpy(b, base, m);
    memset(r, 0, m); r[0] = 1;
    while (e) {
        if (e & 1) { mulmod(r, b, t); memcpy(r, t, m); }
        e >>= 1;
        if (e) { mulmod(b, b, t); memcpy(b, t, m); }
    }
    free(b); free(t);
}

static int is_prime(int n) { if (n < 2) return 0; for (int p = 2; p * p <= n; p++) if (n % p == 0) return 0; return 1; }

int main(void) {
    long long E; int sign;
    if (scanf("%d %lld %d", &m, &E, &sign) != 3) { puts("bad header"); return 2; }
    if (m >= 16384) { puts("m too large for uint16 accumulation"); return 2; }
    int *c = malloc((m + 2) * sizeof(int)), n = 0, v;
    while (n < m + 2 && scanf("%d", &v) == 1) c[n++] = ((v % 3) + 3) % 3;
    int deg_ok = (n == m + 1) && c[m] != 0;
    int prime_ok = is_prime(m);
    if (!deg_ok || !prime_ok) { printf("{\"m\":%d,\"degree_ok\":%d,\"m_prime\":%d,\"verdict\":\"certificate FAILED\"}\n", m, deg_ok, prime_ok); return 1; }
    f = malloc(m + 1);
    int inv = c[m];                       /* 1 or 2, self-inverse mod 3 */
    for (int i = 0; i <= m; i++) f[i] = (c[i] * inv) % 3;
    for (int k = 0; k < 3; k++) { row[k] = malloc(m); for (int i = 0; i < m; i++) row[k][i] = (k * (3 - f[i])) % 3; }
    acc = malloc(3 * m * sizeof(uint16_t)); prod = malloc(2 * m * sizeof(uint16_t));

    /* 2. divisibility */
    uint8_t *xp1 = calloc(m, 1), *xx = calloc(m, 1), *A = malloc(m), *B = malloc(m);
    xp1[0] = 1; xp1[1] = 1; xx[1] = 1;
    powmod(xp1, E, A);
    powmod(xx, E, B);
    B[0] = (B[0] + 1) % 3;                /* x^E + 1 */
    int div_ok = 1;
    for (int i = 0; i < m; i++) if ((A[i] + (sign > 0 ? B[i] : 3 - B[i])) % 3) { div_ok = 0; break; }

    /* 3. irreducibility: g <- g(x^3) mod f, m times, starting from x */
    uint8_t *g = calloc(m, 1); g[1] = 1;
    uint16_t *spread = malloc(3 * m * sizeof(uint16_t));
    for (int it = 0; it < m; it++) {
        memset(spread, 0, 3 * m * sizeof(uint16_t));
        for (int i = 0; i < m; i++) spread[3 * i] = g[i];
        reduce(spread, 3 * (m - 1) + 1, g);
    }
    int frob_ok = (g[1] == 1);
    for (int i = 0; i < m; i++) if (i != 1 && g[i]) frob_ok = 0;
    int noroot_ok = 1;
    for (int x = 0; x < 3; x++) { int s = 0, p = 1; for (int i = 0; i <= m; i++) { s = (s + f[i] * p) % 3; p = (p * x) % 3; } if (!s) noroot_ok = 0; }
    int ok = deg_ok && div_ok && frob_ok && noroot_ok;
    printf("{\"m\":%d,\"E\":%lld,\"eq\":\"%s\",\"degree_ok\":%d,\"divides_ok\":%d,\"frobenius_ok\":%d,\"no_GF3_root\":%d,\"verdict\":\"%s\"}\n",
           m, E, sign > 0 ? "Q2" : "Q3", deg_ok, div_ok, frob_ok, noroot_ok, ok ? "NOT optimal" : "certificate FAILED");
    return ok ? 0 : 1;
}
