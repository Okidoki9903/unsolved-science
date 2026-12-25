/* Core-pair replay. Images >= CORE are private, unequal symbols for J. */
#define SLOTS 6
#define CORE 12
#define PAIRS 66
#define COLLISION 66
#define NONE 255
#define HORIZON 14
#define CAPACITY 262144

typedef unsigned char Byte;
typedef unsigned long long Count;

typedef struct {
    Byte first[PAIRS + 1];
    Byte next[PAIRS];
    Byte external_lower[PAIRS];
    Byte critical;
} Letter;

static Letter letters[2][CAPACITY];
static unsigned count[2];
static int overflow;
static Byte pair_id[CORE][CORE];
static Byte left[PAIRS], right[PAIRS], group[PAIRS];
static Byte lower[PAIRS];
static Byte slot_pair[SLOTS];

typedef struct {
    int m, kind, alternate;
    int image[CORE];
} Enumeration;

static void begin_case(int m)
{
    int id = 0;
    for (int a = 0; a < CORE; ++a) {
        for (int b = a + 1; b < CORE; ++b) {
            pair_id[a][b] = pair_id[b][a] = (Byte)id;
            left[id] = (Byte)a;
            right[id] = (Byte)b;
            int i = a % SLOTS, j = b % SLOTS;
            lower[id] = 1;
            group[id] = (Byte)((i < j) ? SLOTS * i + j : SLOTS * j + i);
            if (i == j) {
                group[id] = NONE;
                slot_pair[i] = (Byte)id;
                if (i >= m)
                    lower[id] = (Byte)(14 + m - i);
            } else if (b < SLOTS) {
                lower[id] = 21;
            } else if (a < SLOTS && i > j) {
                lower[id] = (Byte)(20 - j);
            }
            ++id;
        }
    }
    count[0] = count[1] = 0;
    overflow = 0;
}

static int representative(int slot, int alternate)
{
    return (slot == 0 && alternate) ? SLOTS : slot;
}

static int complement(int state)
{
    return (state + SLOTS) % CORE;
}

static int image_pair(int a, int b)
{
    if (a == b)
        return COLLISION;
    if (a >= CORE || b >= CORE)
        return NONE;
    return pair_id[a][b];
}

static void save_letter(const Enumeration *state)
{
    int hit = 0;
    for (int i = SLOTS; i < CORE; ++i) {
        int target = state->image[i];
        if (target < CORE && target != representative(target % SLOTS, state->alternate)) {
            hit |= 1 << (target % SLOTS);
        }
    }
    if ((hit & (hit - 1)) == 0)
        return; /* At least two complements for defect <= 4. */

    int kind = state->kind;
    if (count[kind] == CAPACITY) {
        overflow = 1;
        return;
    }
    Letter *letter = &letters[kind][count[kind]++];
    letter->critical = (kind == 0) ? pair_id[state->image[5]][SLOTS + state->m] : NONE;
    int imports = 0;
    Byte external[CORE];
    for (int i = 0; i < CORE; ++i)
        external[i] = 0;
    for (int i = 0; i < SLOTS; ++i)
        imports |= 1 << representative(i, state->alternate);
    for (int source = 0; source < CORE; ++source) {
        int target = state->image[source];
        if (target >= CORE)
            continue;
        int bound = (source < SLOTS) ? 21 : 20 - (source - SLOTS);
        if (bound > external[target])
            external[target] = (Byte)bound;
        if (source < SLOTS)
            imports &= ~(1 << target);
    }
    for (int target = 0; target < CORE; ++target) {
        if (imports & (1 << target))
            external[target] = 21;
    }
    for (int p = 0; p <= PAIRS; ++p)
        letter->first[p] = NONE;
    for (int p = 0; p < PAIRS; ++p) {
        int external_bound = 0;
        if (imports & (1 << left[p]))
            external_bound = external[right[p]];
        else if (imports & (1 << right[p]))
            external_bound = external[left[p]];
        letter->external_lower[p] = (Byte)external_bound;
        int a = state->image[left[p]], b = state->image[right[p]];
        int target = image_pair(a, b);
        if (target == NONE)
            continue;
        letter->next[p] = letter->first[target];
        letter->first[target] = (Byte)p;
    }
}

static void assign_x(Enumeration *state, int i, int free_slots)
{
    if (i == free_slots) {
        save_letter(state);
        return;
    }
    int target = state->image[i];
    state->image[i + SLOTS] = target;
    assign_x(state, i + 1, free_slots);
    if (target < CORE && target % SLOTS <= i + 1 &&
        !(state->kind == 0 && target == state->m)) {
        state->image[i + SLOTS] = complement(target);
        assign_x(state, i + 1, free_slots);
    }
}

static void assign_y(Enumeration *state, int i, int free_slots, int used)
{
    if (i == free_slots) {
        assign_x(state, 0, free_slots);
        return;
    }
    state->image[i] = CORE + i; /* A different J symbol for every y source. */
    assign_y(state, i + 1, free_slots, used);
    for (int slot = 0; slot < SLOTS; ++slot) {
        if (used & (1 << slot))
            continue;
        state->image[i] = representative(slot, state->alternate);
        assign_y(state, i + 1, free_slots, used | (1 << slot));
    }
}

static void enumerate(int m, int kind)
{
    int free_slots = m - kind;
    for (int alternate = 0; alternate < 2; ++alternate) {
        Enumeration state;
        state.m = m;
        state.kind = kind;
        state.alternate = alternate;
        int used = 0;
        for (int i = free_slots; i < 5; ++i) {
            state.image[i] = i + 1;
            state.image[i + SLOTS] = i + 1 + SLOTS;
            used |= 1 << (i + 1);
        }
        state.image[11] = (kind == 0) ? m + SLOTS : m;
        for (int slot = 0; slot < m; ++slot) {
            state.image[5] = representative(slot, alternate);
            assign_y(&state, 0, free_slots, used | (1 << slot));
        }
        if (kind == 1) {
            state.image[5] = CORE + 5;
            assign_y(&state, 0, free_slots, used);
        }
    }
}

typedef struct {
    Byte seen[PAIRS], queue[PAIRS + 1];
    int tail;
    Count groups_seen;
} Search;

static int add_bound(Search *search, int p, int d, const Letter *f, const Letter *g, int m)
{
    if (search->seen[p])
        return 1;
    if (d < lower[p] || (p == f->critical && d < 8 + m))
        return 0;
    if (d + 1 < f->external_lower[p] || d + 1 < g->external_lower[p])
        return 0;
    if (group[p] != NONE) {
        Count bit = 1ULL << group[p];
        if (search->groups_seen & bit)
            return 0;
        search->groups_seen |= bit;
    }
    search->seen[p] = 1;
    search->queue[search->tail++] = (Byte)p;
    return 1;
}

static int fits(const Letter *f, const Letter *g, int m)
{
    /* Propagate certified upper bounds through either known letter.
       An unequal pair touching J has distance >= 15 and can never
       enter these layers. Its implied bound is still checked on entry. */
    Search search;
    for (int p = 0; p < PAIRS; ++p)
        search.seen[p] = 0;
    search.queue[0] = COLLISION;
    search.tail = 1;
    search.groups_seen = 0;
    int head = 0;
    for (int d = 1; d <= HORIZON; ++d) {
        int layer_end = search.tail;
        if (d == m) {
            for (int i = 0; i < m; ++i) {
                if (!add_bound(&search, slot_pair[i], d, f, g, m))
                    return 0;
            }
        } else if (d == 8 + m) {
            if (!add_bound(&search, f->critical, d, f, g, m))
                return 0;
        } else if (d > 8 + m) {
            if (!add_bound(&search, slot_pair[14 + m - d], d, f, g, m))
                return 0;
        }
        while (head < layer_end) {
            int target = search.queue[head++];
            for (int letter = 0; letter < 2; ++letter) {
                const Letter *map = letter ? g : f;
                for (int p = map->first[target]; p != NONE; p = map->next[p]) {
                    if (!add_bound(&search, p, d, f, g, m))
                        return 0;
                }
            }
        }
    }
    return 1;
}

#ifdef _WIN32
__declspec(dllexport)
#endif
int replay_case(int m, Count *result)
{
    if (m < 1 || m > 5)
        return -1;
    begin_case(m);
    enumerate(m, 0);
    enumerate(m, 1);
    if (overflow)
        return -2;
    result[0] = count[0];
    result[1] = count[1];
    result[2] = 0;
    for (unsigned i = 0; i < count[0]; ++i) {
        for (unsigned j = 0; j < count[1]; ++j) {
            result[2] += fits(&letters[0][i], &letters[1][j], m);
        }
    }
    return 0;
}
