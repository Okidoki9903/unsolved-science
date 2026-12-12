/* Exhaustive three-orbit check for the group order and operation in extend43.py. */
enum { ORDER = 8, MASKS = 256, ALL = 255, RED = 0, BLUE = 1 };

typedef unsigned char Byte;
typedef unsigned long long Word;

typedef struct {
    int mask;
    Byte neighbors[2][ORDER];
    Byte omega[2][MASKS];
    int rooted_count[2];
    Byte rooted[2][MASKS / 2];
} Internal;

typedef struct {
    int count, normalized_count;
    Byte masks[MASKS], normalized[MASKS];
} Links;

static int product[ORDER][ORDER], inverse[ORDER];
static Byte shifted[ORDER][ORDER][MASKS], reversed[MASKS];
static Byte cardinality[MASKS], common[2][MASKS][MASKS];
static Byte representative[MASKS], transports[MASKS][ORDER], image_count[MASKS];
static Internal internals[MASKS / 2];
static Links links[MASKS / 2][MASKS / 2];

static int multiply(int group, int x, int y)
{
    if (group == 0) return (x + y) & 7;
    if (group == 3) return x ^ y;
    int sign = group == 2 || x < 4 ? 1 : -1;
    int carry = group == 1 && x >= 4 && y >= 4 ? 2 : 0;
    return ((8 + x + sign * y + carry) & 3) + ((x ^ y) & 4);
}

static void make_mask_tables(int group)
{
    for (int x = 0; x < ORDER; ++x) {
        for (int y = 0; y < ORDER; ++y) {
            product[x][y] = multiply(group, x, y);
            if (product[x][y] == 0) inverse[x] = y;
        }
    }
    for (int mask = 1; mask < MASKS; ++mask) {
        int rest = mask & (mask - 1);
        int v = __builtin_ctz((unsigned)mask);
        cardinality[mask] = 1 + cardinality[rest];
        reversed[mask] = reversed[rest] | (1 << inverse[v]);
        for (int x = 0; x < ORDER; ++x) {
            for (int y = 0; y < ORDER; ++y) {
                int w = product[product[x][v]][y];
                shifted[x][y][mask] = shifted[x][y][rest] | (1 << w);
            }
        }
    }
    for (int mask = 0; mask < MASKS; ++mask) {
        Word seen[4] = {0};
        representative[mask] = mask;
        image_count[mask] = 0;
        for (int h = 0; h < ORDER; ++h) {
            int image = shifted[0][inverse[h]][mask];
            if (image < representative[mask]) representative[mask] = image;
            Word bit = 1ull << (image & 63);
            if (!(seen[image >> 6] & bit)) {
                transports[mask][image_count[mask]++] = h;
                seen[image >> 6] |= bit;
            }
        }
        for (int color = RED; color <= BLUE; ++color) {
            Byte *table = common[color][mask];
            table[0] = ALL;
            for (int subset = 1; subset < MASKS; ++subset) {
                int v = __builtin_ctz((unsigned)subset);
                int row = shifted[v][0][mask] ^ (color == BLUE ? ALL : 0);
                table[subset] = row & table[subset & (subset - 1)];
            }
        }
    }
}

static int make_internals(void)
{
    int count = 0;
    for (int mask = 0; mask < MASKS; mask += 2) {
        if (mask != reversed[mask]) continue;
        Internal *graph = &internals[count];
        graph->mask = mask;
        for (int color = RED; color <= BLUE; ++color) {
            Byte *omega = graph->omega[color];
            for (int v = 0; v < ORDER; ++v)
                graph->neighbors[color][v] = common[color][mask][1 << v];
            omega[0] = 0;
            for (int subset = 1; subset < MASKS; ++subset) {
                int rest = subset & (subset - 1);
                int v = __builtin_ctz((unsigned)subset);
                int with_v = 1 + omega[rest & graph->neighbors[color][v]];
                omega[subset] = with_v > omega[rest] ? with_v : omega[rest];
            }
            graph->rooted_count[color] = 0;
            for (int subset = 1; subset < MASKS; subset += 2) {
                if (omega[subset] == cardinality[subset]) {
                    int j = graph->rooted_count[color]++;
                    graph->rooted[color][j] = subset;
                }
            }
        }
        if (graph->omega[RED][ALL] < 4 && graph->omega[BLUE][ALL] < 5) ++count;
    }
    return count;
}

/* A mixed clique can be translated so its part on the left contains 0. */
static int pair_forbidden(const Internal *a, const Internal *b, int mask)
{
    for (int color = RED; color <= BLUE; ++color) {
        int target = 4 + color;
        const Byte *omega = b->omega[color];
        const Byte *neighbors = common[color][mask];
        for (int i = 0; i < a->rooted_count[color]; ++i) {
            int subset = a->rooted[color][i];
            if (cardinality[subset] + omega[neighbors[subset]] >= target)
                return 1;
        }
    }
    return 0;
}

static void make_links(int n)
{
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            Links *list = &links[i][j];
            list->count = list->normalized_count = 0;
            for (int mask = 0; mask < MASKS; ++mask) {
                if (pair_forbidden(&internals[i], &internals[j], mask)) continue;
                list->masks[list->count++] = mask;
                if (representative[mask] == mask)
                    list->normalized[list->normalized_count++] = mask;
            }
        }
    }
}

/* With a fixed singleton in the third orbit, X and Y are its neighbors.
   The remaining clique uses both orbits, with splits 1+2, 1+3, or 2+2. */
static int through_singleton(const Internal *a, const Internal *b,
                             int mask, int x, int y, int color)
{
    int flip = color == BLUE ? ALL : 0;
    x ^= flip;
    y ^= flip;
    const Byte *ao = a->omega[color], *bo = b->omega[color];
    int target = 3 + color;
    if (ao[x] + bo[y] < target) return 0;
    const Byte *forward = common[color][mask];
    if (bo[y] >= target - 1) {
        for (int scan = x; scan; scan &= scan - 1)
            if (bo[y & forward[scan & -scan]] >= target - 1) return 1;
    }
    if (ao[x] >= target - 1) {
        const Byte *backward = common[color][reversed[mask]];
        for (int scan = y; scan; scan &= scan - 1)
            if (ao[x & backward[scan & -scan]] >= target - 1) return 1;
    }
    if (color == BLUE && ao[x] >= 2 && bo[y] >= 2) {
        for (int scan = x; scan; scan &= scan - 1) {
            int first = scan & -scan;
            int v = __builtin_ctz((unsigned)first);
            int neighbors = (scan ^ first) & a->neighbors[color][v];
            for (; neighbors; neighbors &= neighbors - 1) {
                int pair = first | (neighbors & -neighbors);
                if (bo[y & forward[pair]] >= 2) return 1;
            }
        }
    }
    return 0;
}

static int triple_forbidden(const Internal *a, const Internal *b, const Internal *c,
                            int ab, int ac, int bc)
{
    for (int color = RED; color <= BLUE; ++color) {
        if (through_singleton(b, c, bc, ab, ac, color) ||
            through_singleton(a, c, ac, reversed[ab], bc, color) ||
            through_singleton(a, b, ab, reversed[ac], reversed[bc], color))
            return 1;
    }
    return 0;
}

static Word pack(int a, int b, int c, int ab, int ac, int bc)
{
    return (Word)a | ((Word)b << 8) | ((Word)c << 16) |
           ((Word)ab << 24) | ((Word)ac << 32) | ((Word)bc << 40);
}

/* The return value counts all models. Output holds at most limit models. */
#ifdef _WIN32
__declspec(dllexport)
#endif
long long enumerate24(int group, Word *out, int limit)
{
    if (group < 0 || group > 4) return -1;
    make_mask_tables(group);
    int n = make_internals();
    make_links(n);
    long long count = 0;

    for (int i = 0; i < n; ++i) {
        const Internal *a = &internals[i];
        for (int j = 0; j < n; ++j) {
            const Internal *b = &internals[j];
            const Links *ab_list = &links[i][j];
            if (!ab_list->normalized_count) continue;
            for (int k = 0; k < n; ++k) {
                const Internal *c = &internals[k];
                const Links *ac_list = &links[i][k], *bc_list = &links[j][k];
                for (int p = 0; p < ab_list->normalized_count; ++p) {
                    int ab = ab_list->normalized[p];
                    for (int q = 0; q < ac_list->normalized_count; ++q) {
                        int ac = ac_list->normalized[q];
                        for (int r = 0; r < bc_list->count; ++r) {
                            int bc = bc_list->masks[r];
                            if (triple_forbidden(a, b, c, ab, ac, bc)) continue;

                            /* Relabel orbit 1 by x -> x*h^(-1) and orbit 2 by x -> x*g^(-1).
                               One transporter per link image gives a bijection. */
                            long long next = count + image_count[ab] * image_count[ac];
                            if (out && count < limit) {
                                for (int u = 0; u < image_count[ab] && count < limit; ++u) {
                                    int h = transports[ab][u], ih = inverse[h];
                                    for (int v = 0; v < image_count[ac] && count < limit; ++v) {
                                        int g = transports[ac][v], ig = inverse[g];
                                        out[count++] = pack(a->mask, shifted[h][ih][b->mask],
                                            shifted[g][ig][c->mask], shifted[0][ih][ab],
                                            shifted[0][ig][ac], shifted[h][ig][bc]);
                                    }
                                }
                            }
                            count = next;
                        }
                    }
                }
            }
        }
    }
    return count;
}
