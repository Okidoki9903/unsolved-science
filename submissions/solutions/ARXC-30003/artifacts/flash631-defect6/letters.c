/* Finite letter search for the 20-letter bound on cores of 8 to 11 vertices.
 * Build with GCC or Clang for the population-count and trailing-zero builtins.
 */

enum {
    MIN_VERTICES = 8,
    MAX_VERTICES = 11,
    MAX_EDGES = 21,
    MAX_ROWS = 24,
    MAX_MAPS = 450000,
    WORK_SIZE = 4 * MAX_MAPS,
    MAX_FEATURES = 64,
    MIN_GOOD_RANK = 6,
    MIN_CORE_RANK = 7,
    MAX_DEFECT = 4,
    RANK_CHAIN_DEPTH = MIN_GOOD_RANK,
    MAX_INTERSECTIONS = 32768,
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

#define FOR_EACH_BIT(index, mask)                                                          \
    for (Mask bits_##index = (mask), index;                                                \
         bits_##index && (index = first_bit(bits_##index), 1);                             \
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
static int n, m, row_count, map_count, core_rank, feature_count, defect_limit;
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
    int slot = ((selected * 11400714819323198485ULL) >> 52) & (RANK_CACHE_SIZE - 1);
    if (rank_cache_key[slot] == selected)
        return rank_cache_value[slot];

    /*
     * Border a k-by-k 0/1 minor with ones and replace its old entries
     * by 1-2a. The resulting sign matrix has determinant (-2)^k times
     * the minor. Hadamard gives |det| <= (k+1)^((k+1)/2)/2^k < 4300
     * for the original minor when k <= 12. The prime 8191 therefore
     * preserves which minors vanish, so the two ranks agree.
     */
    int basis[MAX_VERTICES][MAX_VERTICES], vector[MAX_VERTICES];
    Mask pivots = 0;
    FOR_EACH_BIT(row, selected)
    {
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
    int missing = 0;
    for (int x = 0; x < n; ++x) {
        if (!(selected & rows_with[x]) && ++missing > 1)
            return 0;
    }
    return row_rank(selected) >= MIN_GOOD_RANK;
}

static int fits_layers(EdgeMask first, EdgeMask last)
{
    return !(first & last) && count_bits(first) + (last ? count_bits(last) : 1) <= m - 12;
}

static int power_ok(Mask core)
{
    /* No point of J participates in a collision. Qf contains all J,
       so the K components for f and f^2 are known exactly. */
    int deficit = n - count_bits(core);
    for (int step = 2; step <= 3; ++step) {
        Mask image = 0;
        FOR_EACH_BIT(x, core)
        image |= bit(candidate.image[x]);
        deficit += count_bits(core) - count_bits(image);
        if (deficit > 4)
            return 0;
        core = candidate.imported | (image & vertices);
    }
    return 1;
}

static int early_fit(int index);
static int filtered;
static int target_index[1 << MAX_VERTICES];
static Mask span_rows[RANK_CHAIN_DEPTH + 1];
static int generated;
static unsigned short import_list[6][1 << MAX_VERTICES];
static int import_count[6];

/* Assign the core images outside the chosen clique fibers. */
static int extend(int depth, EdgeMask first, EdgeMask last, Mask good, Mask core_image)
{
    /* The imported vertices are already in core_image. Each unassigned
       vertex can add at most one core image, and all isolates are covered. */
    if (n - count_bits(core_image) - (order_count - depth) > defect_limit)
        return 1;
    if (depth == order_count) {
        if (!power_ok(core_image) || !check_rows(good))
            return 1;
        if (map_count == MAX_MAPS)
            return 0;
        candidate.layer_one = first;
        candidate.layer_last = last;
        candidate.good_rows = good;
        maps[map_count] = candidate;
        if (generated == MAX_STAT_COUNT)
            return 0;
        ++generated;
        int ok = early_fit(map_count);
        if (ok < 0)
            return 0;
        map_count += ok;
        return 1;
    }

    int x = order[depth];
    Mask targets = vertices & ~candidate.imported;
    FOR_EACH_BIT(y, targets)
    {
        EdgeMask next_first = first, next_last = last;
        Mask next_good = good;
        /* An edge from y to an entrant is the image of a J-K nonedge.
           A good row contains all of J and so cannot contain x. */
        Mask adjacent_entrants = neighbors[y] & candidate.imported;
        if (adjacent_entrants) {
            FOR_EACH_BIT(z, adjacent_entrants)
            next_last |= edge[y][z];
            next_good &= ~rows_with[x];
        }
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
        if (count_bits(next_good) < MIN_GOOD_RANK || !fits_layers(next_first, next_last))
            continue;
        if (next_good != good && !check_rows(next_good))
            continue;
        candidate.image[x] = y;
        if (!extend(depth + 1, next_first, next_last, next_good, core_image | bit(y)))
            return 0;
    }
    return 1;
}

static int choose_imports(Mask fiber_vertices, int fiber_count, Mask good, EdgeMask first)
{
    Mask remaining = vertices & ~fiber_vertices;
    order_count = 0;
    while (remaining) {
        int best = -1, best_score = -1;
        FOR_EACH_BIT(x, remaining)
        {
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

    for (int imp = 0; imp < import_count[fiber_count]; ++imp) {
        Mask imported = import_list[fiber_count][imp];
        Mask pool = all_rows, absent = 0;
        FOR_EACH_BIT(x, imported)
        {
            pool &= rows_with[x];
            absent |= neighbors[x];
        }
        /* The good images cover all but at most the letter defect plus
           the image of one absent input. Taking images loses at most d ranks. */
        if (!pool || count_bits(absent) > defect_limit + 1 ||
            row_rank(pool) < MIN_GOOD_RANK - defect_limit)
            continue;

        Mask present = 0;
        FOR_EACH_BIT(row, pool)
        present |= rows[row];
        if (n - count_bits(present) > defect_limit + 1)
            continue;
        candidate.imported = imported;
        if (!extend(0, first, 0, good, imported))
            return 0;
        if (!fiber_count)
            break;
    }
    return 1;
}

/* Enumerate disjoint clique fibers in increasing mask order. */
static int choose_fibers(Mask used, int fiber_count, Mask good, EdgeMask first, Mask lower)
{
    if (fiber_count && !choose_imports(used, fiber_count, good, first))
        return 0;
    if (fiber_count >= n - 6)
        return 1;

    for (Mask fiber = lower; fiber <= vertices; ++fiber) {
        if ((fiber & used) || count_bits(used | fiber) - (fiber_count + 1) > defect_limit)
            continue;
        EdgeMask next_first = first;
        Mask meeting = 0;
        int clique = 1;
        FOR_EACH_BIT(x, fiber)
        {
            if (fiber & ~(neighbors[x] | bit(x))) {
                clique = 0;
                break;
            }
            meeting |= rows_with[x];
            FOR_EACH_BIT(y, fiber)
            next_first |= edge[x][y];
        }
        if (!clique || count_bits(next_first) > m - 13 || !check_rows(good & meeting))
            continue;
        FOR_EACH_BIT(x, fiber)
        candidate.image[x] = n + fiber_count;
        if (!choose_fibers(used | fiber, fiber_count + 1, good & meeting, next_first,
                           fiber + 1))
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
    defect_limit = m - 13 < MAX_DEFECT ? m - 13 : MAX_DEFECT;

    for (Mask set = 1; set <= vertices; ++set) {
        if (count_bits(set) != n - 6)
            continue;
        int independent = 1;
        FOR_EACH_BIT(x, set)
        {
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
        FOR_EACH_BIT(x, set)
        {
            rows_with[x] |= id;
            FOR_EACH_BIT(y, set)
            rows_with_pair[x][y] |= id;
        }
    }
    all_rows = bit(row_count) - 1;
    for (Mask i = 0; i <= vertices; ++i)
        target_index[i] = -1;
    for (int i = 0; i < row_count; ++i)
        target_index[rows[i]] = i;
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
    FOR_EACH_BIT(row, map->good_rows)
    {
        Mask image = map->imported;
        FOR_EACH_BIT(x, rows[row])
        {
            if (map->image[x] < n)
                image |= bit(map->image[x]);
        }
        int target = target_index[image];
        if (target < 0)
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

static int fits_forward(const Bundle *base, const Action *action, EdgeMask first,
                        EdgeMask last)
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

    Mask good = filtered ? 0 : (base->good_rows & map->good_rows);
    if (!filtered && count_bits(good) < MIN_GOOD_RANK)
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
        if (reached_count > m - 14 + layer || reached_count + last_count > m - 13 + layer)
            return 0;
    }
    if (!fits_forward(base, action, first, last) || (!filtered && !check_rows(good)))
        return 0;

    /* Keep rows whose images under every chosen letter stay in the pool. */
    Mask previous = good;
    for (int depth = 4; !filtered && depth >= 0; --depth) {
        Mask remaining = previous;
        FOR_EACH_BIT(x, previous)
        {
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

static int early_fit(int index)
{
    if (!prepare_action(index))
        return -1;
    Bundle empty = {.good_rows = all_rows};
    return fit(&empty, index, 0);
}

static int search(const Bundle *base, int depth, int offset, int choice_count, int *nodes)
{
    if (*nodes >= 35000)
        return -1;
    ++*nodes;
    if (depth >= MAX_FEATURES || offset > WORK_SIZE ||
        choice_count > (WORK_SIZE - offset) / 2)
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
    FOR_EACH_BIT(x, base->need)
    {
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

static int collect_intersections(Mask source, Mask *letter_groups, int choice_count,
                                 int depth, Mask *intersections)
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
            if (intersection == retained || intersection == intersections[i] ||
                !viable_rank_mask(intersection, depth))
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

static int rank_chain(Mask source, int depth, int choice_count, const Bundle *empty,
                      int *stats)
{
    if (stats[5] >= 150000 || depth < 0 || depth > RANK_CHAIN_DEPTH || choice_count < 0 ||
        choice_count > MAX_MAPS)
        return -1;
    ++stats[5];
    span_rows[depth] = source;
    /* Each lost row needs a letter witnessing its loss at the exact level. */
    if (depth == 0) {
        if (feature_count + row_count >= 64)
            return -1;
        Bundle initial = *empty;
        initial.need |= (all_rows & ~source) << feature_count;
        Mask whole = 0;
        for (int j = 0; j < choice_count; j++) {
            int idx = workspace[j];
            Mask lost = 0;
            FOR_EACH_BIT(r, all_rows & ~source)
            {
                int d = 1;
                while (!(span_rows[d] & bit(r)))
                    ++d;
                if (!(maps[idx].good_rows & bit(r)) ||
                    !(span_rows[d] & bit(actions[idx].row_image[r])))
                    lost |= bit(r);
            }
            features[idx] =
                (features[idx] & (bit(feature_count) - 1)) | (lost << feature_count);
            whole |= features[idx];
        }
        if (initial.need & ~whole)
            return 0;
        return search(&initial, 0, 0, choice_count, &stats[3]);
    }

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
        FOR_EACH_BIT(x, retained)
        {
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

    int count = collect_intersections(source, groups, retained_count, depth, intersections);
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
 * Returns 0 after generating maps, -1 on error. Only the first three
 * statistics are populated.
 */
#ifdef _WIN32
__declspec(dllexport)
#endif
int count_core(int k, const int *adjacency, int *stats)
{
    if (!stats)
        return -1;
    for (int i = 0; i < 6; ++i)
        stats[i] = 0;
    if (!adjacency || k < MIN_VERTICES || k > MAX_VERTICES ||
        !initialize_core(k, adjacency))
        return -1;

    for (int j = 0; j <= n - 6; j++)
        import_count[j] = 0;
    for (int r = 0; r < row_count; r++) {
        Mask row = rows[r];
        for (Mask x = row; x; x = (x - 1) & row) {
            int t = count_bits(x), j = 0;
            while (j < import_count[t] && import_list[t][j] != x)
                j++;
            if (j == import_count[t])
                import_list[t][import_count[t]++] = x;
        }
    }
    import_list[0][0] = 0;
    import_count[0] = 1;
    filtered = 0;
    generated = 0;
    if (!choose_fibers(0, 0, all_rows, 0, 1))
        return -1;
    stats[0] = generated;
    if (map_count && !choose_imports(0, 0, all_rows, 0))
        return -1;
    stats[1] = generated;
    stats[2] = map_count;
    return 0;
}

/* Returns 0 for exclusion, 1 if unresolved, -1 on error. */
#ifdef _WIN32
__declspec(dllexport)
#endif
int check_core(int k, const int *adjacency, int *stats)
{
    if (count_core(k, adjacency, stats) < 0)
        return -1;

    Bundle empty = {.need = bit(feature_count) - 1, .good_rows = all_rows};
    int choice_count = 0;
    for (int i = 0; i < map_count; ++i) {
        features[i] = letter_features(i);
        rank_pools[RANK_CHAIN_DEPTH - 1][choice_count++] = i;
    }
    stats[2] = choice_count;
    filtered = 1;
    int result = rank_chain(all_rows, RANK_CHAIN_DEPTH, choice_count, &empty, stats);
    stats[4] = result == 1;
    return result;
}

/* All maps in the surviving pool respect the earlier distance layers. */
enum { MAX_STEPS = 14, MAX_VARIANTS = 700000 };
static int pools[MAX_STEPS + 1][MAX_MAPS];
static int links[MAX_STEPS + 1][MAX_MAPS];
static EdgeMask variants[MAX_STEPS + 1][MAX_VARIANTS];
static int heads[MAX_STEPS + 1][1 << MAX_EDGES];
static unsigned mark[1 << MAX_EDGES], epoch;
static long long work;
static int calls;
static int touched[16];

/* A map's increment is the part of the next layer it forces.
   Bucket the maps by increment, and form all feasible unions.
   Only the original buckets have nonempty linked lists. */
static int prepare(int h, int amount, EdgeMask prev, EdgeMask used)
{
    EdgeMask *values = variants[h];
    int *head = heads[h], *link = links[h], *pool = pools[h];
    int room = m - count_bits(used) - (14 - h);
    for (int j = 0; j < touched[h]; j++)
        head[values[j]] = 0;
    touched[h] = 0;
    int has = 0;
    if (++epoch == 0) {
        for (int i = 0; i < (1 << MAX_EDGES); ++i)
            mark[i] = 0;
        epoch = 1;
    }
    mark[0] = epoch;
    values[has++] = 0;
    head[0] = 0;
    for (int i = 0; i < amount; i++) {
        int j = pool[i];
        EdgeMask add = maps[j].layer_one;
        if (h > 1) {
            add = 0;
            FOR_EACH_BIT(x, prev) add |= actions[j].edge_preimages[x];
            add &= ~used;
        }
        if (count_bits(add) > room)
            continue;
        if (mark[add] != epoch) {
            if (has == MAX_VARIANTS) {
                touched[h] = has;
                return -1;
            }
            head[add] = 0;
            mark[add] = epoch;
            values[has++] = add;
        }
        link[i] = head[add] - 1;
        head[add] = i + 1;
    }
    /* Generate possible next layers by closure under feasible unions. */
    int basic = has;
    touched[h] = has;
    for (int i = 1; i < basic; i++) {
        EdgeMask a = values[i];
        if (count_bits(a) >= room)
            continue;
        int until = has;
        for (int j = 1; j < until; j++) {
            EdgeMask t = a | values[j];
            if (mark[t] == epoch || count_bits(t) > room)
                continue;
            if (has == MAX_VARIANTS)
                return -1;
            head[t] = 0;
            mark[t] = epoch;
            values[has++] = t;
        }
    }
    return has;
}
static EdgeMask layers[15];
static EdgeMask avoid[MAX_MAPS][14];
/* At stage r, a forced distance-14 edge still requires more
   than r letters after at most 13-r forward steps. An image of
   defect four cannot contain a pair of distance at most two. */
static void plan(int id)
{
    EdgeMask deny = maps[id].layer_last;
    Mask image = maps[id].imported;
    for (int i = 0; i < n; i++)
        if (maps[id].image[i] < n)
            image |= bit(maps[id].image[i]);
    EdgeMask restricted = 0;
    if (n - count_bits(image) == 4) {
        for (int i = 0; i < m; i++)
            if ((bit(edge_left[i]) & image) && (bit(edge_right[i]) & image))
                restricted |= bit(i);
    }
    for (int r = 13; r >= 1; r--) {
        avoid[id][r] = deny | (r <= 2 ? restricted : 0);
        EdgeMask next = deny;
        FOR_EACH_BIT(x, deny) next |= actions[id].edge_images[x];
        deny = next;
    }
}
/* A smaller pool may have lost the only map realizing a previously
   specified layer. Check these layers and the two reachability tests. */
static int enough(int h, const int *choices, int choice_count)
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

    for (int q = 0; q < h; q++) {
        EdgeMask reachable = 0;
        if (q == 0)
            reachable = reached;
        else {
            FOR_EACH_BIT(e, layers[q]) reachable |= preimages[e];
        }
        if (layers[q + 1] & ~reachable)
            return 0;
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

static int peel(int h, int amount, EdgeMask used)
{
    if (++calls > 5000000)
        return -2;
    int *pool = pools[h];
    if (h == 14)
        return 1;
    int options = prepare(h, amount, layers[h - 1], used);
    if (options < 0)
        return -3;
    int *next = pools[h + 1], *head = heads[h], *link = links[h];
    for (int v = 1; v < options; v++) {
        EdgeMask take = variants[h][v], seen = used | take, real = 0;
        int budget = m - count_bits(seen) - (13 - h);
        int size = 0;
        for (EdgeMask subset = take;; subset = (subset - 1) & take) {
            for (int i = head[subset] - 1; i != -1; i = link[i]) {
                int id = pool[i];
                EdgeMask last = maps[id].layer_last;
                if ((avoid[id][h] & seen) || count_bits(last) > budget)
                    continue;
                next[size++] = id;
                real |= subset;
            }
            if (!subset)
                break;
        }
        work += size;
        if (work > 2000000000)
            return -2;
        layers[h] = take;
        if (real != take || !enough(h, next, size))
            continue;
        int code = peel(h + 1, size, seen);
        if (code)
            return code;
    }
    return 0;
}

/* Independent second pass for cores where the rank-first search
   does not finish. A possible thirteenth layer leaves a survivor. */
#ifdef _WIN32
__declspec(dllexport)
#endif
int check_layers(int k, const int *adjacency, int *stats)
{
    if (count_core(k, adjacency, stats) < 0)
        return -1;
    calls = 0;
    work = 0;
    for (int j = 0; j < map_count; j++) {
        pools[1][j] = j;
        plan(j);
    }
    int ret = peel(1, map_count, 0);
    stats[0] = calls;
    stats[1] = (int)work;
    stats[4] = ret == 1;
    return ret;
}
