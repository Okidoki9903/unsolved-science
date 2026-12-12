/* Finite letter search for the 21-letter bound on cores of 8 to 11 vertices.
 * Build with GCC or Clang for the population-count and trailing-zero builtins.
 */

enum {
    MIN_VERTICES = 8,
    MAX_VERTICES = 11,
    MAX_EDGES = 23,
    MAX_ROWS = 63,
    MAX_MAPS = 320000,
    WORK_SIZE = 4 * MAX_MAPS,
    MAX_FEATURES = MAX_EDGES + 2 * MAX_VERTICES + 4,
    MIN_GOOD_RANK = 7,
    MIN_CORE_RANK = 8,
    RANK_CHAIN_DEPTH = MIN_GOOD_RANK,
    MAX_INTERSECTIONS = 8192,
    INTERSECTION_TABLE_SIZE = 2 * MAX_INTERSECTIONS,
    MAX_STAT_COUNT = 2147483647,
    RANK_CACHE_SIZE = 4096,
    PRIME = 8191
};

typedef unsigned long long Mask;
typedef unsigned int EdgeMask;

static Mask bit(int index)
{
    return 1ULL << index;
}

static int count_bits(Mask mask)
{
    return __builtin_popcountll(mask);
}

/* Index of the least set bit in a nonempty mask. */
static int first_bit(Mask mask)
{
    return __builtin_ctzll(mask);
}

#define FOR_EACH_BIT(index, mask)                                           \
    for (Mask bits_##index = (mask), index;                                \
         bits_##index && (index = first_bit(bits_##index), 1);             \
         bits_##index &= bits_##index - 1)

typedef struct {
    Mask good_rows;
    EdgeMask layer_one, layer_last;
    unsigned short imported;
    unsigned char image[MAX_VERTICES];
} Letter;

typedef struct {
    EdgeMask edge_preimages[MAX_EDGES];
    EdgeMask edge_images[MAX_EDGES];
    EdgeMask edges_with_different_image;
    unsigned char row_image[MAX_ROWS];
} Action;

/* Scratch storage, reused for each core. */
static int n, m, row_count, map_count, core_rank, feature_count;
static Mask vertices, all_rows;
static Mask neighbors[MAX_VERTICES];
static EdgeMask edge[MAX_VERTICES][MAX_VERTICES];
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
    if (count_bits(selected) < MIN_GOOD_RANK)
        return 0;
    for (int x = 0; x < n; ++x) {
        if (!(selected & rows_with[x]))
            return 0;
    }
    return row_rank(selected) >= MIN_GOOD_RANK;
}

static int fits_layers(EdgeMask first, EdgeMask last)
{
    return !(first & last)
           && count_bits(first) + (last ? count_bits(last) : 1) <= m - 12;
}

/* Assign the core images outside the chosen clique fibers. */
static int extend(int depth, EdgeMask first, EdgeMask last, Mask good)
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
        EdgeMask next_first = first, next_last = last;
        Mask next_good = good;
        for (int i = 0; i < depth; ++i) {
            int w = order[i];
            unsigned int u = candidate.image[w];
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
        if (count_bits(next_good) < MIN_GOOD_RANK
            || !fits_layers(next_first, next_last))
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
                          Mask good, EdgeMask first)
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
            || row_rank(pool) < MIN_GOOD_RANK - (m - 13))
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
static int choose_fibers(Mask used, int fiber_count, Mask good, EdgeMask first,
                         Mask lower)
{
    if (fiber_count && !choose_imports(used, fiber_count, good, first))
        return 0;
    if (count_bits(first) >= m - 13 || fiber_count >= n - MIN_GOOD_RANK)
        return 1;

    for (Mask fiber = lower; fiber <= vertices; ++fiber) {
        if ((fiber & used) || count_bits(fiber) < 2)
            continue;
        EdgeMask next_first = first;
        Mask meeting = 0;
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

    if (m < 14)
        return 0;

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
    core_rank = row_rank(all_rows);
    feature_count = m + 2 * n + 4;
    return core_rank >= MIN_CORE_RANK && core_rank <= n && feature_count < 64;
}

static int prepare_action(int index)
{
    const Letter *map = &maps[index];
    Action *action = &actions[index];
    action->edges_with_different_image = 0;
    for (int j = 0; j < m; ++j) {
        action->edge_preimages[j] = 0;
        action->edge_images[j] = 0;
    }

    for (int j = 0; j < m; ++j) {
        int x = map->image[edge_left[j]], y = map->image[edge_right[j]];
        if (x == y || x >= n || y >= n || !edge[x][y])
            continue;
        EdgeMask image = edge[x][y];
        action->edge_preimages[first_bit(image)] |= bit(j);
        action->edge_images[j] = image;
        if (image != bit(j))
            action->edges_with_different_image |= bit(j);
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
        action->row_image[row] = (unsigned char)target;
    }
    return 1;
}

static int covers(const int *choices, int choice_count)
{
    EdgeMask reached = 0, preimages[MAX_EDGES] = {0};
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

    EdgeMask wave = reached;
    for (int layer = 2; layer <= 14 && wave; ++layer) {
        EdgeMask add = 0;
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

typedef struct {
    Mask need, good_rows, row_images[MAX_ROWS];
    EdgeMask layer_one, layer_last;
    EdgeMask edge_preimages[MAX_EDGES], edge_images[MAX_EDGES];
} Bundle;

static Mask features[MAX_MAPS];
static int workspace[WORK_SIZE];

static Mask letter_features(int index)
{
    const Letter *map = &maps[index];
    Mask result = map->layer_one | actions[index].edges_with_different_image;

    /* Nontrivial incoming arcs to the core and the extra symbol n,
       followed by nontrivial outgoing arcs from the core. */
    for (int x = 0; x < n; ++x) {
        int y = map->image[x];
        if (y >= n)
            y = n;
        if (x != y)
            result |= bit(m + y) | bit(m + n + 1 + x);
    }
    result |= (Mask)map->imported << m;
    if (map->imported)
        result |= bit(m + 2 * n + 1);
    if (row_rank(map->good_rows) < core_rank)
        result |= bit(m + 2 * n + 2);
    if (map->layer_last)
        result |= bit(m + 2 * n + 3);
    return result;
}

static int fits_forward(const Bundle *base, const Action *action,
                        EdgeMask first, EdgeMask last)
{
    int first_count = first ? count_bits(first) : 1;
    EdgeMask reached = last, wave = last;

    /* After at most j letter applications to the last-layer edges, their
       images have distance >= 14-j. Reserve layers 1 through 13-j. */
    for (int j = 1; j <= 12 && wave; ++j) {
        EdgeMask add = 0;
        FOR_EACH_BIT(x, wave)
            add |= base->edge_images[x] | action->edge_images[x];
        if (add & first)
            return 0;
        wave = add & ~reached;
        reached |= add;
        if (count_bits(reached) > m - 12 + j - first_count)
            return 0;
    }
    return 1;
}

static int fit(const Bundle *base, int index, Bundle *dest)
{
    const Letter *map = &maps[index];
    const Action *action = &actions[index];
    EdgeMask first = base->layer_one | map->layer_one;
    EdgeMask last = base->layer_last | map->layer_last;
    if (!fits_layers(first, last))
        return 0;

    Mask good = base->good_rows & map->good_rows;
    if (count_bits(good) < MIN_GOOD_RANK)
        return 0;

    EdgeMask reached = first, wave = first;
    int last_count = count_bits(last);
    for (int layer = 2; layer <= 13 && wave; ++layer) {
        EdgeMask add = 0;
        FOR_EACH_BIT(x, wave)
            add |= base->edge_preimages[x] | action->edge_preimages[x];
        if (add & last)
            return 0;
        wave = add & ~reached;
        reached |= add;
        int reached_count = count_bits(reached);
        if (reached_count > m - 14 + layer
            || reached_count + last_count > m - 13 + layer)
            return 0;
    }
    if (!fits_forward(base, action, first, last) || !check_rows(good))
        return 0;

    /* Keep rows whose images under every chosen letter stay in the pool. */
    Mask previous = good;
    for (int depth = 5; depth >= 0; --depth) {
        Mask remaining = previous;
        FOR_EACH_BIT(x, previous) {
            Mask image = base->row_images[x] | bit(action->row_image[x]);
            if (image & ~previous)
                remaining &= ~bit(x);
        }
        if (remaining == previous)
            break;
        if (row_rank(remaining) < depth + 1)
            return 0;
        Mask present = 0;
        FOR_EACH_BIT(x, remaining)
            present |= rows[x];
        if (count_bits(present) < n - 6 + depth)
            return 0;
        previous = remaining;
    }

    if (dest) {
        dest->need = base->need & ~features[index];
        dest->good_rows = good;
        dest->layer_one = first;
        dest->layer_last = last;
        for (int j = 0; j < m; ++j) {
            dest->edge_preimages[j] = base->edge_preimages[j] | action->edge_preimages[j];
            dest->edge_images[j] = base->edge_images[j] | action->edge_images[j];
        }
        FOR_EACH_BIT(x, good)
            dest->row_images[x] = base->row_images[x] | bit(action->row_image[x]);
    }
    return 1;
}

static int search(const Bundle *base, int depth, int offset, int choice_count,
                  int *nodes)
{
    if (*nodes == MAX_STAT_COUNT)
        return -1;
    ++*nodes;
    if (depth > feature_count || offset > WORK_SIZE
        || choice_count > (WORK_SIZE - offset) / 2)
        return -1;

    const int *pool = workspace + offset;
    if (!covers(pool, choice_count))
        return 0;
    if (!base->need)
        return 1;

    int hits[MAX_FEATURES] = {0};
    for (int j = 0; j < choice_count; ++j) {
        FOR_EACH_BIT(x, features[pool[j]] & base->need)
            ++hits[x];
    }
    int rarest = choice_count + 1;
    Mask obligation = 0;
    FOR_EACH_BIT(x, base->need) {
        if (hits[x] < rarest) {
            rarest = hits[x];
            obligation = bit(x);
        }
    }
    if (!rarest)
        return 0;

    int next_offset = offset + choice_count;
    int *rest = workspace + next_offset;
    /* Branch on the first witness in the pool order. The witness stays
       eligible so the child's covering test can still use its action. */
    for (int i = 0; i < choice_count; ++i) {
        int witness = pool[i];
        if (!(features[witness] & obligation))
            continue;
        Bundle next;
        if (!fit(base, witness, &next))
            continue;

        int remaining = 0;
        for (int j = 0; j < choice_count; ++j) {
            int candidate = pool[j];
            if (j < i && (features[candidate] & obligation))
                continue;
            if (fit(&next, candidate, 0))
                rest[remaining++] = candidate;
        }
        if (remaining) {
            int result = search(&next, depth + 1, next_offset, remaining, nodes);
            if (result)
                return result;
        }
    }
    return 0;
}

/* Per-depth storage keeps the parent's ordered pool and row masks intact. */
static int rank_pools[RANK_CHAIN_DEPTH][MAX_MAPS];
static Mask retained_rows[RANK_CHAIN_DEPTH][MAX_MAPS];
static Mask rank_intersections[RANK_CHAIN_DEPTH][MAX_INTERSECTIONS];

/* These buffers are reused after each node has built its intersections. */
static unsigned short intersection_index[INTERSECTION_TABLE_SIZE];
static unsigned short touched_slots[MAX_INTERSECTIONS];
static unsigned char allowed_group[MAX_INTERSECTIONS];

static int viable_rank_mask(Mask selected, int depth)
{
    if (count_bits(selected) < depth || row_rank(selected) < depth)
        return 0;
    Mask present = 0;
    FOR_EACH_BIT(x, selected)
        present |= rows[x];
    return count_bits(present) >= n - 6 + depth - 1;
}

static int remember_mask(Mask selected, Mask *intersections, int *count)
{
    int slot = (selected * 11400714819323198485ULL) >> 50;
    while (intersection_index[slot]) {
        int index = intersection_index[slot] - 1;
        if (intersections[index] == selected)
            return index;
        slot = (slot + 1) & (INTERSECTION_TABLE_SIZE - 1);
    }
    if (*count == MAX_INTERSECTIONS)
        return -1;
    int index = (*count)++;
    intersections[index] = selected;
    intersection_index[slot] = index + 1;
    touched_slots[index] = slot;
    return index;
}

static int collect_intersections(Mask source, Mask *letter_groups,
                                 int choice_count, int depth, Mask *intersections)
{
    int count = 0, result = -1;
    if (remember_mask(source, intersections, &count) < 0)
        return -1;

    for (int j = 0; j < choice_count; ++j) {
        Mask retained = letter_groups[j];
        int previous_count = count;
        int group = remember_mask(retained, intersections, &count);
        if (group < 0)
            goto clear_table;
        letter_groups[j] = group;
        if (group < previous_count)
            continue;

        /* The older masks are already closed under viable intersections.
           Failure of either viability bound persists in smaller masks. */
        for (int i = 1; i < previous_count; ++i) {
            Mask intersection = retained & intersections[i];
            if (intersection == retained || intersection == intersections[i]
                || !viable_rank_mask(intersection, depth))
                continue;
            if (remember_mask(intersection, intersections, &count) < 0)
                goto clear_table;
        }
    }
    result = count;

clear_table:
    for (int i = 0; i < count; ++i)
        intersection_index[touched_slots[i]] = 0;
    return result;
}

static int rank_chain(Mask source, int depth, int choice_count,
                      const Bundle *empty, int *stats)
{
    if (stats[5] == MAX_STAT_COUNT || depth < 0 || depth > RANK_CHAIN_DEPTH
        || choice_count < 0 || choice_count > MAX_MAPS)
        return -1;
    ++stats[5];
    if (depth == 0)
        return search(empty, 0, 0, choice_count, &stats[3]);

    int rank = row_rank(source);
    if (rank < depth || rank > n)
        return -1;
    int *pool = rank_pools[depth - 1];
    Mask *groups = retained_rows[depth - 1];
    Mask *intersections = rank_intersections[depth - 1];
    int retained_count = 0;
    for (int j = 0; j < choice_count; ++j) {
        int index = pool[j];
        const Action *action = &actions[index];
        Mask retained = source & maps[index].good_rows;
        FOR_EACH_BIT(x, retained) {
            if (!(source & bit(action->row_image[x])))
                retained &= ~bit(x);
        }
        if (!viable_rank_mask(retained, depth))
            continue;
        groups[retained_count] = retained;
        pool[retained_count++] = index;
    }
    if (!covers(pool, retained_count))
        return 0;

    int count = collect_intersections(source, groups, retained_count, depth,
                                      intersections);
    if (count < 0)
        return -1;
    int *next_pool = depth > 1 ? rank_pools[depth - 2] : workspace;
    for (int j = 1; j < count; ++j) {
        Mask target = intersections[j];
        /* Equal rank would give the alphabet an invariant lifted span. */
        if (row_rank(target) >= rank)
            continue;

        for (int i = 0; i < count; ++i)
            allowed_group[i] = (target & ~intersections[i]) == 0;
        int next_count = 0;
        for (int i = 0; i < retained_count; ++i) {
            if (allowed_group[groups[i]])
                next_pool[next_count++] = pool[i];
        }
        if (!covers(next_pool, next_count))
            continue;
        int result = rank_chain(target, depth - 1, next_count, empty, stats);
        if (result)
            return result;
    }
    return 0;
}

/*
 * adjacency holds k bit masks for a simple undirected graph.
 * The six stats are mixing letters, all letters, individually fitting
 * letters, rare-feature search nodes, whether a bundle survived, and
 * rank-chain calls. Calls are serial.
 * Returns 0 for exclusion, 1 if unresolved, -1 on error.
 */
#ifdef _WIN32
__declspec(dllexport)
#endif
int check_core(int k, const int *adjacency, int *stats)
{
    if (!stats)
        return -1;
    for (int i = 0; i < 6; ++i)
        stats[i] = 0;
    if (!adjacency || k < MIN_VERTICES || k > MAX_VERTICES
        || !initialize_core(k, adjacency))
        return -1;

    if (!choose_fibers(0, 0, all_rows, 0, 1))
        return -1;
    stats[0] = map_count;
    if (map_count && !choose_imports(0, 0, all_rows, 0))
        return -1;
    stats[1] = map_count;

    Bundle empty = {.need = bit(feature_count) - 1, .good_rows = all_rows};
    int choice_count = 0;
    for (int i = 0; i < map_count; ++i) {
        if (!prepare_action(i))
            return -1;
        if (fit(&empty, i, 0)) {
            features[i] = letter_features(i);
            rank_pools[RANK_CHAIN_DEPTH - 1][choice_count++] = i;
        }
    }
    stats[2] = choice_count;
    int result = rank_chain(all_rows, RANK_CHAIN_DEPTH, choice_count, &empty, stats);
    stats[4] = result == 1;
    return result;
}
