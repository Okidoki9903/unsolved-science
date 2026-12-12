/* Finite letter search for a core on 9 through 11 vertices. */

enum {
    MIN_VERTICES = 9,
    MAX_VERTICES = 11,
    MAX_EDGES = 19,
    MAX_ROWS = 63,
    MAX_MAPS = 8192,
    RANK_CACHE_SIZE = 4096,
    PRIME = 8191
};

typedef unsigned long long Mask;

static Mask bit(int index)
{
    return 1ULL << index;
}

static int count_bits(Mask mask)
{
    int count = 0;
    for (; mask; mask &= mask - 1)
        ++count;
    return count;
}

/* Index of the least set bit in a nonempty mask. */
static int first_bit(Mask mask)
{
    int index = 0;
    for (int width = 32; width; width /= 2) {
        if (!(mask & (bit(width) - 1))) {
            mask >>= width;
            index += width;
        }
    }
    return index;
}

#define FOR_EACH_BIT(index, mask)                                           \
    for (Mask bits_##index = (mask), index;                                \
         bits_##index && (index = first_bit(bits_##index), 1);             \
         bits_##index &= bits_##index - 1)

typedef struct {
    Mask layer_one;
    Mask layer_last;
    Mask good_rows;
    Mask imported;
    unsigned char image[MAX_VERTICES];
} Letter;

typedef struct {
    Mask edge_preimages[MAX_EDGES];
    Mask row_image[MAX_ROWS];
} Action;

/* Scratch storage, reused for each core. */
static int n, m, row_count, map_count;
static Mask vertices, all_rows;
static Mask neighbors[MAX_VERTICES];
static Mask edge[MAX_VERTICES][MAX_VERTICES];
static int edge_left[MAX_EDGES], edge_right[MAX_EDGES];
static Mask rows[MAX_ROWS];
static Mask rows_with[MAX_VERTICES], rows_with_pair[MAX_VERTICES][MAX_VERTICES];
static Mask rank_cache_key[RANK_CACHE_SIZE];
static unsigned char rank_cache_value[RANK_CACHE_SIZE];
static Letter maps[MAX_MAPS], candidate;
static Action actions[MAX_MAPS];
static int order[MAX_VERTICES], order_count;

static int row_rank(Mask selected)
{
    if (!selected)
        return 0;
    int slot = ((selected * 11400714819323198485ULL) >> 52)
               & (RANK_CACHE_SIZE - 1);
    if (rank_cache_key[slot] == selected)
        return rank_cache_value[slot];

    /*
     * Border a k-by-k 0/1 minor with ones and replace its old entries
     * by 1-2a. The resulting sign matrix has determinant (-2)^k times
     * the minor. Hadamard gives |det| <= (k+1)^((k+1)/2)/2^k <= 1458
     * for the original minor when k <= 11. The prime 8191 therefore
     * preserves which minors vanish, so the two ranks agree.
     */
    int basis[MAX_VERTICES][MAX_VERTICES], vector[MAX_VERTICES];
    Mask pivots = 0;
    FOR_EACH_BIT(row, selected) {
        for (int j = 0; j < n; ++j)
            vector[j] = (rows[row] >> j) & 1;
        for (int j = 0; j < n; ++j) {
            if (!vector[j])
                continue;
            if (!(pivots & bit(j))) {
                pivots |= bit(j);
                for (int k = j; k < n; ++k)
                    basis[j][k] = vector[k];
                break;
            }
            for (int k = j + 1; k < n; ++k) {
                long a = (long)vector[k] * basis[j][j];
                long b = (long)vector[j] * basis[j][k];
                vector[k] = (int)((a - b) % PRIME);
            }
        }
    }
    rank_cache_key[slot] = selected;
    return rank_cache_value[slot] = count_bits(pivots);
}

static int check_rows(Mask selected)
{
    if (count_bits(selected) < 8)
        return 0;
    for (int x = 0; x < n; ++x) {
        if (!(selected & rows_with[x]))
            return 0;
    }
    return row_rank(selected) >= 8;
}

static int fits_layers(Mask first, Mask last)
{
    return !(first & last)
           && count_bits(first) + (last ? count_bits(last) : 1) <= m - 12;
}

/* Assign the core images outside the chosen clique fibers. */
static int extend(int depth, Mask first, Mask last, Mask good)
{
    if (depth == order_count) {
        if (!check_rows(good))
            return 1;
        if (map_count == MAX_MAPS)
            return 0;
        candidate.layer_one = first;
        candidate.layer_last = last;
        candidate.good_rows = good;
        maps[map_count++] = candidate;
        return 1;
    }

    int x = order[depth];
    Mask targets = vertices & ~candidate.imported;
    FOR_EACH_BIT(z, candidate.imported)
        targets &= ~neighbors[z];

    FOR_EACH_BIT(y, targets) {
        Mask next_first = first, next_last = last, next_good = good;
        for (int i = 0; i < depth; ++i) {
            int w = order[i], u = candidate.image[w];
            if (y == u) {
                if (!edge[w][x]) {
                    next_good = 0;
                    break;
                }
                next_first |= edge[w][x];
            } else if (edge[y][u] && !edge[w][x]) {
                next_last |= edge[y][u];
                next_good &= ~rows_with_pair[w][x];
            }
        }
        if (count_bits(next_good) < 8 || !fits_layers(next_first, next_last))
            continue;
        if (next_good != good && !check_rows(next_good))
            continue;
        candidate.image[x] = y;
        if (!extend(depth + 1, next_first, next_last, next_good))
            return 0;
    }
    return 1;
}

static int choose_imports(Mask fiber_vertices, int fiber_count,
                          Mask good, Mask first)
{
    Mask remaining = vertices & ~fiber_vertices;
    order_count = 0;
    while (remaining) {
        int best = -1, best_score = -1;
        FOR_EACH_BIT(x, remaining) {
            int score = 0;
            FOR_EACH_BIT(row, good & rows_with[x])
                score += 1 << count_bits(rows[row] & ~remaining);
            if (score > best_score) {
                best_score = score;
                best = x;
            }
        }
        order[order_count++] = best;
        remaining ^= bit(best);
    }

    for (Mask imported = 0; imported <= vertices; ++imported) {
        if (count_bits(imported) != fiber_count)
            continue;
        Mask pool = all_rows, absent = 0;
        FOR_EACH_BIT(x, imported) {
            pool &= rows_with[x];
            absent |= neighbors[x];
        }
        if (!pool || count_bits(absent) > m - 13
            || row_rank(pool) < 8 - (m - 13))
            continue;

        Mask present = 0;
        FOR_EACH_BIT(row, pool)
            present |= rows[row];
        if (n - count_bits(present) > m - 13)
            continue;
        candidate.imported = imported;
        if (!extend(0, first, 0, good))
            return 0;
        if (!fiber_count)
            break;
    }
    return 1;
}

/* Enumerate disjoint clique fibers in increasing mask order. */
static int choose_fibers(Mask used, int fiber_count, Mask good, Mask first,
                         Mask lower)
{
    if (fiber_count && !choose_imports(used, fiber_count, good, first))
        return 0;
    if (count_bits(first) >= m - 13 || fiber_count >= n - 8)
        return 1;

    for (Mask fiber = lower; fiber <= vertices; ++fiber) {
        if ((fiber & used) || count_bits(fiber) < 2)
            continue;
        Mask next_first = first, meeting = 0;
        int clique = 1;
        FOR_EACH_BIT(x, fiber) {
            if (fiber & ~(neighbors[x] | bit(x))) {
                clique = 0;
                break;
            }
            meeting |= rows_with[x];
            FOR_EACH_BIT(y, fiber)
                next_first |= edge[x][y];
        }
        if (!clique || count_bits(next_first) > m - 13
            || !check_rows(good & meeting))
            continue;
        FOR_EACH_BIT(x, fiber)
            candidate.image[x] = n + fiber_count;
        if (!choose_fibers(used | fiber, fiber_count + 1, good & meeting,
                           next_first, fiber + 1))
            return 0;
    }
    return 1;
}

static int initialize_core(int k, const int *adjacency)
{
    n = k;
    m = row_count = map_count = 0;
    vertices = bit(n) - 1;
    for (int i = 0; i < RANK_CACHE_SIZE; ++i)
        rank_cache_key[i] = 0;

    for (int x = 0; x < n; ++x) {
        neighbors[x] = (Mask)adjacency[x];
        if (neighbors[x] & (~vertices | bit(x)))
            return 0;
        rows_with[x] = 0;
        for (int y = 0; y < n; ++y)
            edge[x][y] = rows_with_pair[x][y] = 0;
    }
    for (int x = 0; x < n; ++x) {
        for (int y = x + 1; y < n; ++y) {
            int connected = (neighbors[x] & bit(y)) != 0;
            if (connected != ((neighbors[y] & bit(x)) != 0))
                return 0;
            if (connected) {
                if (m == MAX_EDGES)
                    return 0;
                edge_left[m] = x;
                edge_right[m] = y;
                edge[x][y] = edge[y][x] = bit(m++);
            }
        }
    }

    for (Mask set = 1; set <= vertices; ++set) {
        if (count_bits(set) != n - 6)
            continue;
        int independent = 1;
        FOR_EACH_BIT(x, set) {
            if (neighbors[x] & set) {
                independent = 0;
                break;
            }
        }
        if (!independent)
            continue;
        if (row_count == MAX_ROWS)
            return 0;
        rows[row_count] = set;
        Mask id = bit(row_count++);
        FOR_EACH_BIT(x, set) {
            rows_with[x] |= id;
            FOR_EACH_BIT(y, set)
                rows_with_pair[x][y] |= id;
        }
    }
    all_rows = bit(row_count) - 1;
    return row_rank(all_rows) >= 9;
}

static int prepare_action(int index)
{
    const Letter *map = &maps[index];
    Action *action = &actions[index];
    for (int j = 0; j < m; ++j)
        action->edge_preimages[j] = 0;

    for (int j = 0; j < m; ++j) {
        int x = map->image[edge_left[j]], y = map->image[edge_right[j]];
        if (x == y || x >= n || y >= n || !edge[x][y])
            continue;
        action->edge_preimages[first_bit(edge[x][y])] |= bit(j);
    }
    FOR_EACH_BIT(row, map->good_rows) {
        Mask image = map->imported;
        FOR_EACH_BIT(x, rows[row]) {
            if (map->image[x] < n)
                image |= bit(map->image[x]);
        }
        int target = 0;
        while (target < row_count && rows[target] != image)
            ++target;
        if (target == row_count)
            return 0;
        action->row_image[row] = bit(target);
    }
    return 1;
}

static int compatible(int i, int j, int k)
{
    Mask first = maps[i].layer_one | maps[j].layer_one | maps[k].layer_one;
    Mask last = maps[i].layer_last | maps[j].layer_last | maps[k].layer_last;
    if (!fits_layers(first, last))
        return 0;
    Mask good = maps[i].good_rows & maps[j].good_rows & maps[k].good_rows;
    if (count_bits(good) < 8)
        return 0;

    const Action *a = &actions[i], *b = &actions[j], *c = &actions[k];
    Mask reached = first, wave = first;
    for (int layer = 2; layer <= 13 && wave; ++layer) {
        Mask add = 0;
        FOR_EACH_BIT(x, wave)
            add |= a->edge_preimages[x] | b->edge_preimages[x]
                   | c->edge_preimages[x];
        if (add & last)
            return 0;
        wave = add & ~reached;
        reached |= add;
        if (count_bits(reached) > m - 14 + layer)
            return 0;
    }
    if (!check_rows(good))
        return 0;

    /* Keep rows whose images under all three maps stay in the pool. */
    for (int depth = 6; depth >= 0; --depth) {
        Mask remaining = good;
        FOR_EACH_BIT(x, good) {
            if (!(good & a->row_image[x]) || !(good & b->row_image[x])
                || !(good & c->row_image[x]))
                remaining &= ~bit(x);
        }
        if (remaining == good)
            break;
        if (row_rank(remaining) < depth + 1)
            return 0;
        Mask present = 0;
        FOR_EACH_BIT(x, remaining)
            present |= rows[x];
        if (count_bits(present) < n - 6 + depth)
            return 0;
        good = remaining;
    }
    return 1;
}

static int covers(const int *choices, int choice_count)
{
    Mask reached = 0;
    Mask preimages[MAX_EDGES] = {0};
    Mask reach_from[MAX_VERTICES + 1] = {0};
    for (int j = 0; j < choice_count; ++j) {
        int t = choices[j];
        reached |= maps[t].layer_one;
        for (int x = 0; x < m; ++x)
            preimages[x] |= actions[t].edge_preimages[x];

        /* The extra symbol n stands for the vertices outside the core. */
        reach_from[n] |= maps[t].imported;
        for (int x = 0; x < n; ++x) {
            int y = maps[t].image[x];
            reach_from[x] |= bit(y >= n ? n : y);
        }
    }

    Mask wave = reached;
    for (int layer = 2; layer <= 14 && wave; ++layer) {
        Mask add = 0;
        FOR_EACH_BIT(x, wave)
            add |= preimages[x];
        wave = add & ~reached;
        reached |= add;
    }
    if (reached != bit(m) - 1)
        return 0;

    for (int x = 0; x <= n; ++x) {
        reach_from[x] |= bit(x);
        for (int y = 0; y <= n; ++y) {
            if (reach_from[y] & bit(x))
                reach_from[y] |= reach_from[x];
        }
    }
    for (int x = 0; x <= n; ++x) {
        if (reach_from[x] != bit(n + 1) - 1)
            return 0;
    }
    return 1;
}

/*
 * adjacency holds k bit masks for a simple undirected graph.
 * stats reports mixing maps, all maps, initial covering pools, and survivors.
 * Calls are serial. Returns 0 for exclusion, 1 for survivors, -1 for an error.
 */
#ifdef _WIN32
__declspec(dllexport)
#endif
int check_core(int k, const int *adjacency, int *stats)
{
    if (!stats)
        return -1;
    for (int i = 0; i < 4; ++i)
        stats[i] = 0;
    if (!adjacency || k < MIN_VERTICES || k > MAX_VERTICES
        || !initialize_core(k, adjacency))
        return -1;

    if (!choose_fibers(0, 0, all_rows, 0, 1))
        return -1;
    int mixing = map_count;
    stats[0] = mixing;
    if (!mixing)
        return 0;
    if (!choose_imports(0, 0, all_rows, 0))
        return -1;
    stats[1] = map_count;

    static int pool[MAX_MAPS], subset[MAX_MAPS];
    static unsigned char valid[MAX_MAPS];
    for (int i = 0; i < map_count; ++i) {
        if (!prepare_action(i))
            return -1;
    }
    for (int i = 0; i < map_count; ++i)
        valid[i] = compatible(i, i, i);

    for (int i = 0; i < mixing; ++i) {
        if (!valid[i])
            continue;
        int size = 0;
        for (int j = 0; j < map_count; ++j) {
            if (valid[j] && compatible(i, j, i))
                pool[size++] = j;
        }
        if (!covers(pool, size))
            continue;
        ++stats[2];

        /* Delete maps that have no covering pool with the mixing root. */
        int previous_size;
        do {
            previous_size = size;
            for (int a = 0; a < size;) {
                int t = pool[a];
                if (i == t) {
                    ++a;
                    continue;
                }
                int subset_size = 0;
                for (int b = 0; b < size; ++b) {
                    if (compatible(i, t, pool[b]))
                        subset[subset_size++] = pool[b];
                }
                if (covers(subset, subset_size))
                    ++a;
                else
                    pool[a] = pool[--size];
            }
            if (!covers(pool, size)) {
                size = 0;
                break;
            }
        } while (size < previous_size);
        if (size)
            ++stats[3];
    }
    return stats[3] != 0;
}
