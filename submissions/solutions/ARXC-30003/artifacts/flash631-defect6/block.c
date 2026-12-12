/* Search across cores with the same spanning partition into cliques. */
typedef unsigned long long U;
typedef unsigned char Byte;
#define EACH(i, v)                                                                         \
    for (U tmp##i = (v), i; tmp##i && (i = __builtin_ctzll(tmp##i), 1);                    \
         tmp##i &= tmp##i - 1)
#define BIT(i) (1ULL << (i))
#define PC(v) __builtin_popcountll(v)
enum { N = 11, S = 5, R = 48, P = 55, MAP = 380000, CACHE = 1 << 16 };
typedef struct {
    Byte f[N], row[R], turn, split, lifts;
    unsigned short v;
    U merge, danger, may, early_danger;
    Byte to[P];
} Action;
static Action act[MAP];
static int n, s, nr, np, count, block[N], id[1 << N], pe[N][N], ex[P], ey[P];
static U blocks[S], root, sw, A, B, V[7], rows[R], cross[P], internal, units, top;
static U cache_keys[CACHE];
static Byte cache_ranks[CACHE];
static int meter[20];

static int rank_of(U rows_to_use)
{
    if (!rows_to_use)
        return 0;
    int slot = (rows_to_use * 11400714819323198485ULL) >> 48;
    if (cache_keys[slot] == rows_to_use)
        return cache_ranks[slot];
    int piv = 0, base[N][N];
    EACH(r, rows_to_use)
    {
        int v[N];
        for (int i = 0; i < n; i++)
            v[i] = (rows[r] >> i) & 1;
        for (int i = 0; i < n; i++) {
            if (!v[i])
                continue;
            if (!(piv & (1 << i))) {
                piv |= 1 << i;
                for (int j = i; j < n; j++)
                    base[i][j] = v[j];
                break;
            }
            for (int j = i + 1; j < n; j++)
                v[j] = (v[j] * base[i][i] - v[i] * base[i][j]) % 8191;
        }
        if (PC(piv) >= 7)
            break;
    }
    cache_keys[slot] = rows_to_use;
    return cache_ranks[slot] = PC(piv);
}
/* U is a bit set of vertices, transversal indices, pairs or obligations.
   Rows are encoded by their chosen core vertices. B=0 denotes a missing state.
   V[i] holds all transversals in the current span at depth i. */
static int begin(int k, const int *bs, U a, U b, U other)
{
    n = k;
    s = k - 6;
    A = a;
    B = b;
    sw = other;
    count = nr = np = 0;
    for (int i = 0; i < 20; i++)
        meter[i] = 0;
    for (int i = 0; i < CACHE; i++)
        cache_keys[i] = 0;
    top = BIT(n) - 1;
    units = root = internal = 0;
    for (int i = 0; i < s; i++) {
        blocks[i] = bs[i];
        if ((units & blocks[i]) || PC(blocks[i]) < 2 || (blocks[i] & ~top))
            return 0;
        root |= blocks[i] & -blocks[i];
        units |= blocks[i];
        EACH(x, blocks[i]) block[x] = i;
    }
    if (units != top || !A || (root & (A | B)) || !other || root == sw)
        return 0;
    for (int i = 0; i <= 6; i++)
        V[i] = 0;
    for (U r = 0; r <= top; r++) {
        id[r] = -1;
        if (PC(r) != s)
            continue;
        int valid = 1;
        for (int i = 0; i < s; i++)
            if (!(blocks[i] & r))
                valid = 0;
        if (!valid)
            continue;
        if (nr == R)
            return 0;
        if (r == root)
            V[0] |= BIT(nr);
        if (r == root || r == sw)
            V[1] |= BIT(nr);
        if (!!(r & A) == !!(r & B))
            V[5] |= BIT(nr);
        V[6] |= BIT(nr);
        id[r] = nr;
        rows[nr++] = r;
    }
    for (int x = 0; x < n; x++)
        for (int y = x + 1; y < n; y++) {
            pe[x][y] = pe[y][x] = np;
            ex[np] = x;
            ey[np] = y;
            if (block[x] == block[y])
                internal |= BIT(np);
            U z = 0;
            for (int j = 0; j < nr; j++)
                if ((rows[j] & BIT(x)) && (rows[j] & BIT(y)))
                    z |= BIT(j);
            cross[np++] = z;
        }
    return rank_of(V[6]) == 7 && rank_of(V[5]) == 6 && PC(V[1]) == 2 && !(V[1] & ~V[5]);
}
static int aim[S], owner[N], side, order[6], roots[N], switching;
static Byte image[N];

static int save(U v, U present)
{
    ++meter[0];
    if (PC(present) < n - 4)
        return 1;
    /* Qf contains all J so the third step has a known core input. */
    int d = n - PC(present);
    for (int pass = 0; pass < 2; pass++) {
        U im = 0;
        EACH(x, present) im |= BIT(image[x]);
        d += PC(present) - PC(im);
        if (d > 4)
            return 1;
        present = (im & top) | v;
    }
    ++meter[1];
    if (count == MAP)
        return 0;
    Action *a = &act[count];
    a->v = v;
    a->turn = switching;
    a->split = side;
    a->danger = a->merge = 0;
    for (int x = 0; x < n; x++)
        a->f[x] = image[x];
    U val = v;
    for (int x = 0; x < n; x++)
        if (image[x] < n)
            val |= BIT(image[x]);
    EACH(z, v) EACH(w, val & ~BIT(z)) a->danger |= BIT(pe[z][w]);
    a->early_danger = 0;
    for (int i = 0; i < n; i++)
        if (image[i] < n && (B || !(A & BIT(i)))) {
            EACH(z, v) a->early_danger |= BIT(pe[z][image[i]]);
        }
    EACH(z, v) EACH(w, v & ~BIT(z)) a->early_danger |= BIT(pe[z][w]);
    for (int i = 0; i < np; i++) {
        int x = image[ex[i]], y = image[ey[i]];
        if (x == y)
            a->merge |= BIT(i);
        a->to[i] = (x >= n || y >= n || x == y) ? P : pe[x][y];
    }
    EACH(j, V[5])
    {
        U out = v;
        EACH(x, rows[j]) if (image[x] < n) out |= BIT(image[x]);
        if (id[out] < 0)
            return 0;
        a->row[j] = id[out];
    }
    ++count;
    return 1;
}

static int fill(int q, U v, U present)
{
    if (PC(present) + 6 - q < n - 4)
        return 1;
    if (q == 6)
        return save(v, present);
    int x = order[q], t = owner[x];
    if (t < 0) {
        /* The exceptional state missing at depth five goes to another
           paired slot. Reaching a singleton would double it. */
        int old = aim[block[x]];
        U dest = top & ~v;
        if (old < s)
            dest &= ~blocks[old];
        EACH(y, dest)
        {
            image[x] = y;
            if (!fill(q + 1, v, present | BIT(y)))
                return 0;
        }
    } else if (aim[t] < s) {
        EACH(y, blocks[aim[t]])
        {
            image[x] = y;
            if (!fill(q + 1, v, present | BIT(y)))
                return 0;
        }
    } else {
        image[x] = n + t;
        if (!fill(q + 1, v, present))
            return 0;
    }
    return 1;
}
static int assign(int i, U free)
{
    if (i == s) {
        U z = switching ? sw : root;
        U v = 0;
        for (int j = 0; j < s; j++) {
            int t = aim[j];
            image[roots[j]] = t < s ? __builtin_ctzll(z & blocks[t]) : n + j;
            if (free & BIT(j))
                v |= z & blocks[j];
        }
        return fill(0, v, z);
    }
    aim[i] = s;
    if (!assign(i + 1, free))
        return 0;
    EACH(j, free)
    {
        aim[i] = j;
        if (!assign(i + 1, free ^ BIT(j)))
            return 0;
    }
    return 1;
}
static int generate(void)
{
    for (int i = 0; i < s; i++)
        roots[i] = __builtin_ctzll(blocks[i]);
    for (side = 0; side <= 1; side++) {
        int q = 0;
        EACH(x, top & ~root)
        {
            order[q++] = x;
            int t = block[x];
            if (side && (A & BIT(x)))
                t = B ? block[__builtin_ctzll(B)] : -1;
            if (side && (B & BIT(x)))
                t = block[__builtin_ctzll(A)];
            owner[x] = t;
        }
        for (switching = 0; switching <= 1; switching++)
            if (!assign(0, BIT(s) - 1))
                return 0;
        meter[2 + side] = count;
    }
    return 1;
}
/* Every internal pair must reach a collision within 14 steps.
   The contracted graph must be strongly connected. */
static U possible, smallEdges;
/* A pair that starts a short merge can have both endpoints pulled
   back together with all their preimages. Test the rank of the rows
   meeting that fiber at most once. */
static void valid_targets(Action *f)
{
    f->may = 0;
    EACH(p, internal)
    {
        int q = f->to[p];
        if (q == P || q == (int)p)
            continue;
        int u = ex[q], v = ey[q];
        U sources = 0;
        for (int x = 0; x < n; x++)
            if (f->f[x] == u || f->f[x] == v)
                sources |= BIT(x);
        if (PC(sources) > 2) {
            U allowed = V[6];
            EACH(r, V[6]) if (PC(rows[r] & sources) > 1) allowed &= ~BIT(r);
            if (rank_of(allowed) < 7)
                continue;
        }
        f->may |= BIT(p);
    }
}
static int covers(const int *pool, int size)
{
    if (size < 1)
        return 0;
    U back[P + 1] = {0}, graph[N + 1] = {0}, one = 0;
    int turn = 0, split = 0;
    for (int j = 0; j < size; j++) {
        Action *f = &act[pool[j]];
        turn |= f->turn;
        split |= f->split;
        graph[n] |= f->v;
        for (int x = 0; x < n; x++)
            graph[x] |= BIT(f->f[x] >= n ? n : f->f[x]);
        one |= f->merge;
        for (int p = 0; p < np; p++)
            if (!((internal & ~f->may) & BIT(p)))
                back[f->to[p]] |= BIT(p);
    }
    if (!turn || !split || !one)
        return 0;
    U seen = one, wave = one;
    for (int h = 1; h < 14 && wave; h++) {
        U add = 0;
        EACH(p, wave) add |= back[p];
        wave = add & ~seen;
        seen |= wave;
    }
    if (smallEdges) {
        U ok = one & smallEdges, last = ok;
        while (last) {
            U add = 0;
            EACH(q, last) add |= back[q];
            last = add & smallEdges & ~ok;
            ok |= last;
        }
        if (ok != smallEdges)
            return 0;
    }
    possible = seen;
    if (internal & ~seen)
        return 0;
    for (int i = 0; i <= n; i++) {
        graph[i] |= BIT(i);
        for (int j = 0; j <= n; j++)
            if (graph[j] & BIT(i))
                graph[j] |= graph[i];
    }
    for (int i = 0; i <= n; i++)
        if (graph[i] != BIT(n + 1) - 1)
            return 0;
    return 1;
}

static int passes_one(const Action *f)
{
    U gone = 0, need = internal, danger = f->danger;
    /* Preimages of collisions and mandatory edges give additional
       forbidden rows in the six-step family. */
    for (int i = 0; i < np; i++) {
        int j = i;
        for (int h = 1; h <= 20; h++) {
            if (f->merge & BIT(j)) {
                if (h <= 14)
                    need |= BIT(i);
                if (h < 14 && (danger & BIT(i)))
                    return 0;
                if (h <= 15 && (cross[i] & V[5])) {
                    /* test collectively below */
                    gone |= cross[i];
                }
                if ((cross[i] & V[0]) || (h <= 19 && (cross[i] & V[1])))
                    return 0;
                break;
            }
            j = f->to[j];
            if (j == P || j == i)
                break;
            if (internal & BIT(j)) {
                if (h == 1)
                    gone |= cross[i];
                if (h <= 6 && ((cross[i] & V[0]) || (h <= 5 && (cross[i] & V[1]))))
                    return 0;
            }
        }
    }
    U available = V[6];
    EACH(i, need & ~internal) available &= ~cross[i];
    return rank_of(available) == 7 && rank_of(V[5] & ~gone) == 6;
}

static int active[5][MAP];
#define GRP 1024
static int reduced[5][MAP], lists[5][MAP], head[5][GRP], next[5][MAP];
static U candidate[5][GRP];
static int leaf(int size);
/* An action either preserves the whole span or identifies the
   preceding one. Group the second kind by the transversals retained. */
static int descent(int depth, int size)
{
    if (++meter[6] > 400000)
        return -4;
    if (depth == 1) {
        ++meter[7];
        if (size > meter[8])
            meter[8] = size;
        if (meter[9] > 2147483647 - size)
            return -9;
        meter[9] += size;
        return leaf(size);
    }
    int *pool = active[depth - 1], *to = active[depth - 2], *full = reduced[depth - 1];
    int *heads = head[depth - 1], *ids = lists[depth - 1], *link = next[depth - 1];
    U *groups = candidate[depth - 1];
    U src = V[depth];
    int g = 0, same = 0;
    for (int j = 0; j < size; j++) {
        int id = pool[j];
        Action *f = act + id;
        f->lifts &= ~((1u << (depth + 1)) - 1);
        U keep = src;
        EACH(x, src) if (!(src & BIT(f->row[x]))) keep &= ~BIT(x);
        if (keep == src) {
            full[same++] = id;
            continue;
        }
        if ((V[1] & ~keep) || rank_of(keep) != depth)
            continue;
        U present = 0;
        EACH(x, keep) present |= rows[x];
        if (PC(present) < s + depth - 1)
            continue;
        if (!B && PC(present) > s + depth - 1)
            continue;
        int q = 0;
        while (q < g && groups[q] != keep)
            ++q;
        if (q == g) {
            if (g == GRP)
                return -5;
            groups[g] = keep;
            heads[g++] = -1;
        }
        f->lifts |= BIT(depth);
        ids[j] = id;
        link[j] = heads[q];
        heads[q] = j;
    }
    for (int q = 0; q < g; q++) {
        int ns = same;
        for (int j = 0; j < same; j++)
            to[j] = full[j];
        for (int j = heads[q]; j != -1; j = link[j])
            to[ns++] = ids[j];
        V[depth - 1] = groups[q];
        if (!covers(to, ns))
            continue;
        unsigned int lifts = 0;
        for (int j = 0; j < ns; j++)
            lifts |= act[to[j]].lifts;
        if ((lifts >> depth) != (unsigned)((1u << (6 - depth)) - 1))
            continue;
        int x = descent(depth - 1, ns);
        if (x)
            return x;
    }
    return 0;
}

static int screen(void)
{
    int u = 0;
    for (int i = 0; i < count; i++)
        if (passes_one(&act[i])) {
            valid_targets(&act[i]);
            active[4][u++] = i;
            act[i].lifts = 0;
        }
    meter[4] = u;
    meter[5] = covers(active[4], u);
    return meter[5] ? descent(5, u) : 0;
}
typedef struct {
    U back[P], req, one, danger, mandates, early_danger;
    int used[56], len;
} Bundle;
static U pre[MAP][P], want[MAP], kin[MAP];
static int smallspace[5 * MAP];
static int max_checks = 480000000;

static int loss(int i, U in, U *out)
{
    const Action *f = &act[i];
    U now = 0;
    EACH(x, in) now |= BIT(f->f[x]);
    if (out)
        *out = (now & top) | f->v;
    return PC(in) - PC(now);
}

static int products(const Bundle *old, int next)
{
    int d = old->len;
    for (int a = 0; a <= d; a++) {
        int i = a < d ? old->used[a] : next;
        U first = kin[i];
        int deficit = n - PC(first);
        for (int b = 0; b <= d; b++) {
            int j = b < d ? old->used[b] : next;
            U second;
            int d2 = deficit + loss(j, first, &second);
            if (d2 > 4)
                return 0;
            for (int c = (a == d || b == d) ? 0 : d; c <= d; c++) {
                int k = c < d ? old->used[c] : next;
                if (d2 + loss(k, second, 0) > 4)
                    return 0;
            }
        }
    }
    return 1;
}

static int earlyBound;
static U deadline[15];
/* Propagate common upper bounds on distances. Internal pairs are
   mandatory by step 14. Some of them carry earlier deadlines. */
static int consistent(const Bundle *base, int id, Bundle *write)
{
    U danger = base->danger | act[id].danger;
    U danger14 = base->early_danger | act[id].early_danger;
    U one = base->one | act[id].merge;
    if (danger & one || PC(one) > 8)
        return 0;
    U reached = 0, wave = one, blocked = 0, mandates = 0;
    for (int h = 1; h <= 20; h++) {
        if (h <= 14)
            wave |= deadline[h] & ~reached;
        if (h == earlyBound)
            wave |= smallEdges & ~reached;
        if (h == 14)
            wave |= internal & ~reached;
        reached |= wave;
        if (h <= 13 && (reached & danger))
            return 0;
        if (h == 14 && (reached & danger14))
            return 0;
        if (h <= 14 && PC(reached) > h + 7)
            return 0;
        U add = 0;
        EACH(i, wave)
        {
            blocked |= cross[i];
            add |= base->back[i] | pre[id][i];
        }
        if (h == 14)
            mandates = reached;
        if (h >= 14 && rank_of(V[20 - h] & ~blocked) != 21 - h)
            return 0;
        wave = add & ~reached;
        if (!wave && h < 13 && !earlyBound && B)
            h = 13;
    }
    if (base->len && !products(base, id))
        return 0;
    if (write) {
        write->early_danger = danger14;
        write->one = one;
        write->danger = danger;
        write->req = base->req & ~want[id];
        write->mandates = mandates;
        for (int i = 0; i < np; i++)
            write->back[i] = base->back[i] | pre[id][i];
        for (int i = 0; i < base->len; i++)
            write->used[i] = base->used[i];
        write->used[base->len] = id;
        write->len = base->len + 1;
    }
    return 1;
}
/* For a required merge unavailable using the chosen maps, a completion
   needs an extra arc from a pair reachable by just the chosen maps.
   An incomplete directed state graph likewise needs an arc leaving a
   forward-closed set. */
static Byte is_extra[56][MAP];
static int extra(const Bundle *base, const int *pool, int amount)
{
    int use = base->len;
    U hit = base->one, wave = hit;
    for (int h = 2; h <= 14 && wave; h++) {
        U add = 0;
        EACH(x, wave) add |= base->back[x];
        wave = add & ~hit;
        hit |= add;
    }
    U missing = base->mandates & ~hit;
    if (missing) {
        int root = __builtin_ctzll(missing);
        U from = BIT(root), step = from;
        for (int h = 1; h <= 13 && step; h++) {
            U next = 0;
            for (int j = 0; j < np; j++)
                if (base->back[j] & step)
                    next |= BIT(j);
            step = next & ~from;
            from |= step;
        }
        int total = 0;
        for (int i = 0; i < amount; i++) {
            int idx = pool[i];
            const Action *f = act + idx;
            int good = (from & f->merge) != 0;
            EACH(x, from)
            {
                int q = f->to[x];
                if (q != P && (possible & BIT(q)) && !(base->back[q] & BIT(x)) &&
                    q != (int)x) {
                    good = 1;
                    break;
                }
            }
            total += is_extra[use][idx] = good;
        }
        return total;
    }
    U lines[N + 1] = {0};
    for (int i = 0; i < use; i++) {
        const Action *f = act + base->used[i];
        lines[n] |= f->v;
        for (int x = 0; x < n; x++)
            lines[x] |= BIT(f->f[x] >= n ? n : f->f[x]);
    }
    for (int i = 0; i <= n; i++) {
        lines[i] |= BIT(i);
        for (int j = 0; j <= n; j++)
            if (lines[j] & BIT(i))
                lines[j] |= lines[i];
    }
    for (int i = 0; i <= n; i++)
        if (lines[i] != BIT(n + 1) - 1) {
            U X = lines[i];
            int total = 0;
            for (int j = 0; j < amount; j++) {
                int idx = pool[j];
                const Action *f = act + idx;
                U dst = (X & BIT(n)) ? f->v : 0;
                EACH(x, X & top) dst |= BIT(f->f[x] >= n ? n : f->f[x]);
                total += is_extra[use][idx] = (dst & ~X) != 0;
            }
            return total;
        }
    meter[13] = amount;
    meter[14] = use;
    for (int j = 0; j < 4 && j < use; j++)
        meter[15 + j] = base->used[j];
    return -1;
}
static int search(const Bundle *base, int offset, int size)
{
    if (++meter[10] > 8000000 || base->len > 53 || offset + 2 * size > 5 * MAP)
        return -6;
    const int *pool = smallspace + offset;
    if (!covers(pool, size) || (base->mandates & ~possible))
        return 0;
    if (!base->req) {
        int missing = extra(base, pool, size);
        if (missing < 0)
            return 1;
        if (!missing)
            return 0;
    }
    int freq[64] = {0};
    for (int i = 0; i < size; i++)
        EACH(t, want[pool[i]] & base->req)++ freq[t];
    int best = size + 1;
    U pivot = 0;
    EACH(t, base->req) if (freq[t] < best)
    {
        best = freq[t];
        pivot = BIT(t);
    }
    if (!best)
        return 0;
    int *to = smallspace + offset + size;
    for (int i = 0; i < size; i++) {
        int id = pool[i];
        if (pivot ? !(want[id] & pivot) : !is_extra[base->len][id])
            continue;
        Bundle branch;
        if (!consistent(base, id, &branch))
            continue;
        int num = 0;
        for (int j = 0; j < size; j++) {
            int t = pool[j];
            if (j < i && (pivot ? (want[t] & pivot) != 0 : is_extra[base->len][t]))
                continue;
            if (++meter[11] > max_checks)
                return -7;
            if (t == id || consistent(&branch, t, 0))
                to[num++] = t;
        }
        if (!num)
            continue;
        int v = search(&branch, offset + size, num);
        if (v)
            return v;
    }
    return 0;
}
static int originals[MAP];
static U doubles[MAP];
/* For up to 13 internal pairs enumerate H, those with no path to
   collision along internal pairs. rho[t] groups the pairs by the
   first depth at which both endpoints have appeared in the union. */
static int hsearch(Bundle *empty, int len)
{
    int nm = PC(internal);
    if (!len || nm > 13)
        return search(empty, 0, len);
    for (int j = 0; j < len; j++) {
        int i = smallspace[j];
        originals[j] = i;
        const Action *f = act + i;
        U d = 0;
        if (f->split) {
            EACH(x, A)
            {
                int y = f->f[x];
                if (y >= n)
                    continue;
                EACH(z, kin[i] & ~BIT(y)) d |= BIT(pe[y][z]);
            }
            EACH(x, B)
            {
                int y = f->f[x];
                if (y >= n)
                    continue;
                EACH(z, kin[i] & ~BIT(y)) d |= BIT(pe[y][z]);
            }
        }
        doubles[i] = d & internal;
    }
    U splitEdges = 0, except = 0;
    EACH(p, internal)
    {
        int x = ex[p], y = ey[p];
        if (((A | B) >> x ^ (A | B) >> y) & 1)
            splitEdges |= BIT(p);
        else if (!B && (blocks[block[x]] & A))
            except |= BIT(p);
    }
    U rho[7] = {0};
    if (!B) {
        U seen = 0;
        for (int i = 0; i <= 6; i++) {
            EACH(r, V[i]) seen |= rows[r];
            EACH(p, internal)
            if ((seen & BIT(ex[p])) && (seen & BIT(ey[p]))) rho[i] |= BIT(p);
        }
        for (int i = 6; i > 0; i--)
            rho[i] &= ~rho[i - 1];
    }
    for (U H = internal; H; H = (H - 1) & internal) {
        if (!(H & splitEdges) || (H & except))
            continue;
        U late = H;
        for (int j = 0; j <= 14; j++)
            deadline[j] = 0;
        int stop = 0;
        if (!B) {
            int first = 1, lastUnique = 0;
            while (first <= 6 && !(rho[first] & H))
                ++first;
            for (int t = first; t <= 6; t++) {
                if (!(rho[t] & H))
                    stop = 1;
                if (PC(rho[t] & H) == 1)
                    lastUnique = t;
            }
            if (stop)
                continue;
            for (int t = first; t <= lastUnique; t++) {
                deadline[14 + first - t] = rho[t] & H;
                if (t > first)
                    late &= ~rho[t];
            }
        }
        int amount = 0;
        U got = 0, exit = 0;
        empty->req |= BIT(53);
        for (int j = 0; j < len; j++) {
            int id = originals[j];
            const Action *f = act + id;
            if ((f->merge & H) || (f->split && !(doubles[id] & late)))
                continue;
            int valid = 1;
            U step = 0;
            EACH(p, H)
            {
                U q = BIT(f->to[p]);
                if ((q & internal) && !(q & H)) {
                    valid = 0;
                    break;
                }
                if ((f->may & BIT(p)) && !(q & internal))
                    step |= BIT(p);
            }
            if (!valid)
                continue;
            exit |= step;
            want[id] = (want[id] & ~BIT(53)) | (step ? BIT(53) : 0);
            got |= want[id];
            smallspace[amount++] = id;
        }
        if (!exit || got != empty->req || !covers(smallspace, amount))
            continue;
        meter[12]++;
        smallEdges = internal & ~H;
        earlyBound = PC(smallEdges);
        int r = search(empty, 0, amount);
        for (int i = 0; i <= 14; i++)
            deadline[i] = 0;
        smallEdges = 0;
        earlyBound = 0;
        if (r)
            return r;
    }
    return 0;
}
/* The obligation bits are the switch, a splitter, four rank drops,
   outgoing and incoming state arrows, and internal pair moves.
   Bit 53 is reserved for a move leaving H. */
static int leaf(int size)
{
    Bundle empty = {0};
    int len = 0;
    int start = 6 + 2 * (n + 1);
    empty.req = BIT(start + PC(internal)) - 1;
    for (int j = 0; j < size; j++) {
        int id = active[0][j];
        const Action *f = &act[id];
        U req = (f->lifts & 60) | f->turn | (f->split << 1);
        U now = f->v;
        for (int p = 0; p < np; p++)
            pre[id][p] = 0;
        for (int p = 0; p < np; p++)
            if (f->to[p] != P && f->to[p] != p)
                pre[id][f->to[p]] |= BIT(p);
        for (int x = 0; x < n; x++) {
            int y = f->f[x] < n ? f->f[x] : n;
            if (x != y)
                req |= BIT(6 + x) | BIT(6 + n + 1 + y);
            if (y < n)
                now |= BIT(y);
        }
        if (f->v)
            req |= BIT(6 + n);
        EACH(y, f->v) req |= BIT(6 + n + 1 + y);
        kin[id] = now;
        int bit = start;
        EACH(p, internal)
        {
            if ((f->merge | f->may) & BIT(p))
                req |= BIT(bit);
            ++bit;
        }
        want[id] = req;
        if (consistent(&empty, id, 0))
            smallspace[len++] = id;
    }
    int result = hsearch(&empty, len);
    for (int q = 0; q <= 14; q++)
        deadline[q] = 0;
    return result;
}
#ifdef _WIN32
__declspec(dllexport)
#endif
int run(int k, const int *bs, int a, int b, int t, int *out)
{
    if (k < 8 || k > N || !begin(k, bs, a, b, t))
        return -2;
    int code = generate() ? screen() : -3;
    for (int i = 0; i < 20; i++)
        out[i] = meter[i];
    return code;
}
