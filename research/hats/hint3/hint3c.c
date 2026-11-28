/*
 * SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
 *
 * SPDX-License-Identifier: MIT
 */

/*
 * Three players: upper bounds on V_3 from the hint game of Buhler et al.
 * (arXiv 1407.4711) with the hint I2 to A, a hint HB to B and none to C,
 * PROVED by a search over all the plans of C.
 *
 * usage: hint3c HB --selftest
 *        hint3c HB --anneal L SECONDS SEED      a lower estimate (heuristic)
 *        hint3c HB --exhaust                    all partitions, no pruning
 *                                               (at most 7 columns)
 *        hint3c HB --frame-max FAMILY           the maxima of sub-hints
 *        hint3c HB --prove N FAMILY [CHECKPOINT]
 *
 * HB: W4, W6, A3, A3:MASK (the linear parts a = 1..7 with bit a-1 of the
 * hexadecimal MASK, each with its two constants), or K:c,c,... (K rows,
 * each column a hexadecimal mask of the rows where it has a 1; every
 * column must have K/2 bits).  FAMILY: sets of columns ("frames") as
 * hexadecimal masks separated by commas; a mask preceded by `o` stands
 * for all its images under the symmetries; frames have at most 7
 * columns and together must contain every column.
 *
 * The game (same as hintc.c).  A's stack is one of the two columns of
 * I2, B's is one of the m columns of HB (k rows).  C sees the two columns
 * and points at a level of his own fair stack: only the partition of the
 * 2m pairs (ca, cb) into classes matters, each class being a fair bit.
 * For a coloring x of the classes, A and B answer as well as possible.
 * A's answer ra wins only pairs with ca = ra, so that with B's answers
 * (r0, r1) to A's two columns, A's best answer to cb wins one pair iff
 *     (HB[r0][cb] and x[g(0,cb)]) or (HB[r1][cb] and x[g(1,cb)]),
 * and
 *     best(x) = max over (r0, r1) of the number of such cb.
 * The value of the plan is E_x best(x) / (2m); the maximum over all the
 * partitions is an upper bound on V_3.
 *
 * Elements.  The pair (ca, cb) is the element 2 cb + ca; the search
 * places the elements in this order, so the order of the columns of HB
 * on the command line is the order of the search.  A partition is a
 * restricted-growth string: the class of an element is at most the
 * number of classes used before it.
 *
 * Statement proved by --prove N: for every partition, with n classes,
 *     score = 2^(2m - n) * sum over the 2^n colorings of best(x)  <=  N,
 * i.e. value <= N / (2m * 2^(2m)).  (Scores are 2^(2m) times the mean of
 * best: integers.)  The partitions of score N are counted, up to the
 * symmetries and in all.  The program fails ("NOT proved") if it meets a
 * partition above N.
 *
 * A partial partition is dropped, with all the partitions that extend
 * it, by three rules, each one proved in the comment next to its code:
 *  (a) frames: `cover * best <= sum over the frames of best of the frame`,
 *      with a table of the maxima of every frame over the completions of
 *      every partial partition of its elements;
 *  (b) symmetries: some symmetry sends it to a partial partition that
 *      comes earlier;
 *  (c) the rest: `best <= best of the first t columns + best of the
 *      others`, with the exact score of the first t columns and the
 *      maximum of the sub-hint made of the others (computed here by
 *      going through all its partitions; used when at most 5 columns
 *      are left).
 * The first 2 * (HINT3_DEPTH / 2) elements (default 10) are placed one by
 * one with (a) and (b); what survives is a list of tasks, done in
 * parallel, where columns are placed whole, with (a), (b) and (c).  With
 * a CHECKPOINT file, each finished task is written to it and a later run
 * with the same arguments goes on from there (the partitions of score N
 * found by the tasks already done are not printed again, only counted).
 *
 * Environment: HINT3_DEPTH (see above); HINT3_SAMPLE=K does one task in
 * K and claims nothing; HINT3_STRICT also drops what can only reach N
 * exactly (then equality is not examined); HINT3_SYM=J uses the
 * symmetries on the first J elements only.
 *
 * No input or output other than the standard streams and the checkpoint
 * file named on the command line.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXM 20           /* columns of HB */
#define MAXK 8            /* rows of HB */
#define MAXE (2 * MAXM)   /* elements */

/* ---- the hint ---- */

static int K, M, E;           /* rows, columns, elements = 2 M */
static uint32_t row[MAXK];    /* row[r]: the columns with a 1 in row r */
static int colbits[MAXM];     /* column c as a mask of rows */

/* ones[s]: the number of columns in the set s (a table: the compiler's
   own count is a function call without special flags) */
static uint8_t *ones;

static void build_ones(void) {
    ones = malloc((size_t)1 << M);
    ones[0] = 0;
    for (uint32_t s = 1; s < (uint32_t)1 << M; s++) ones[s] = (uint8_t)(ones[s >> 1] + (s & 1));
}

static int add_column(int mask) {
    if (M == MAXM || __builtin_popcount((unsigned)mask) * 2 != K) return 0;
    colbits[M] = mask;
    for (int r = 0; r < K; r++)
        if (mask >> r & 1) row[r] |= (uint32_t)1 << M;
    M++;
    return 1;
}

static int make_weight(int rows) {
    K = rows;
    for (int s = 0; s < 1 << rows; s++)
        if (__builtin_popcount((unsigned)s) * 2 == rows && !add_column(s)) return 0;
    return 1;
}

static int make_affine3(unsigned parts) {
    K = 8;
    for (int a = 1; a < 8; a++)
        for (int b = 0; b < 2; b++) {
            if (!(parts >> (a - 1) & 1)) continue;
            int mask = 0;
            for (int x = 0; x < 8; x++)
                if ((__builtin_popcount((unsigned)(a & x)) + b) & 1) mask |= 1 << x;
            if (!add_column(mask)) return 0;
        }
    return 1;
}

static int make_hint(const char *name) {
    int ok;
    if (!strcmp(name, "W4")) ok = make_weight(4);
    else if (!strcmp(name, "W6")) ok = make_weight(6);
    else if (!strcmp(name, "A3")) ok = make_affine3(127);
    else if (!strncmp(name, "A3:", 3)) ok = make_affine3((unsigned)strtoul(name + 3, NULL, 16));
    else {
        char *end;
        long rows = strtol(name, &end, 10);
        if (*end != ':' || rows < 2 || rows > MAXK) return 0;
        K = (int)rows;
        ok = 1;
        while (ok && *end) {
            const char *p = end + 1;
            long mask = strtol(p, &end, 16);
            if (end == p || (*end && *end != ',') || mask < 0 || mask >= 1 << K) return 0;
            ok = add_column((int)mask);
        }
    }
    E = 2 * M;
    if (!ok || M == 0) return 0;
    build_ones();
    return 1;
}

/* ---- the exact score of a partition ---- */

/* The sum over the 2^n colorings of best(x), for the partition of the
   elements listed in `elem` (natural numbers, `count` of them) given by
   `block` (block[i]: the class of elem[i], below n).  Columns outside the
   list count for nothing. */
static uint64_t score(const uint8_t *elem, const uint8_t *block, int count, int n) {
    uint32_t m0[MAXE], m1[MAXE];
    memset(m0, 0, (size_t)n * sizeof(uint32_t));
    memset(m1, 0, (size_t)n * sizeof(uint32_t));
    for (int i = 0; i < count; i++) {
        if (elem[i] & 1) m1[block[i]] |= (uint32_t)1 << (elem[i] >> 1);
        else m0[block[i]] |= (uint32_t)1 << (elem[i] >> 1);
    }
    uint32_t x0 = 0, x1 = 0;
    uint64_t total = 0;
    for (uint64_t g = 0;; g++) { /* Gray code over the colorings */
        uint32_t part0[MAXK], part1[MAXK];
        for (int r = 0; r < K; r++) {
            part0[r] = row[r] & x0;
            part1[r] = row[r] & x1;
        }
        int best = 0;
        for (int r0 = 0; r0 < K; r0++)
            for (int r1 = 0; r1 < K; r1++) {
                int won = ones[part0[r0] | part1[r1]];
                if (won > best) best = won;
            }
        total += (uint64_t)best;
        if (g + 1 == (uint64_t)1 << n) break;
        int bit = __builtin_ctzll(g + 1);
        x0 ^= m0[bit]; /* the classes are disjoint: xor adds or removes */
        x1 ^= m1[bit];
    }
    return total;
}

/* The same sum, by the definition of the game word for word as in
   hintc.c (`value`), with HA = I2: slow, for the checks only. */
static uint64_t score_by_definition(const uint8_t *block, int n) {
    static const int ha[2][2] = {{1, 0}, {0, 1}};
    uint64_t total = 0;
    for (uint32_t x = 0; x < (uint32_t)1 << n; x++) {
        int best = 0;
        for (int code = 0; code < K * K; code++) {
            int rb[2] = {code % K, code / K}; /* B's answer to A's column */
            int won = 0;
            for (int cb = 0; cb < M; cb++) {
                int top = 0;
                for (int ra = 0; ra < 2; ra++) {
                    int count = 0;
                    for (int ca = 0; ca < 2; ca++)
                        count += ha[ra][ca] & (colbits[cb] >> rb[ca] & 1) &
                                 (int)(x >> block[2 * cb + ca] & 1);
                    if (count > top) top = count;
                }
                won += top;
            }
            if (won > best) best = won;
        }
        total += (uint64_t)best;
    }
    return total;
}

static uint64_t rng_state = 88172645463325252ULL;
static uint32_t rng(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17;
    return (uint32_t)(rng_state >> 16);
}
static double uniform(void) { return (double)rng() / 4294967296.0; }

static uint64_t gcd(uint64_t a, uint64_t b) {
    while (b) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static void print_value(const char *what, uint64_t total, int n) {
    /* total / (2^n * 2M) */
    uint64_t den = ((uint64_t)1 << n) * (uint64_t)E, d = gcd(total, den);
    printf("%s %llu/%llu = %llu/%llu = %.6f\n", what, (unsigned long long)total,
           (unsigned long long)den, (unsigned long long)(total / d),
           (unsigned long long)(den / d), (double)total / (double)den);
}

/* ---- annealing: a lower estimate, nothing proved ---- */

static int anneal(int classes, double seconds, uint64_t seed) {
    uint8_t elem[MAXE], g[MAXE], keep[MAXE];
    rng_state ^= seed * 0xD1B54A32D192ED03ULL;
    for (int i = 0; i < 20; i++) rng();
    for (int e = 0; e < E; e++) {
        elem[e] = (uint8_t)e;
        g[e] = (uint8_t)(rng() % (uint32_t)classes);
    }
    uint64_t cur = score(elem, g, E, classes), best = cur;
    memcpy(keep, g, sizeof g);
    double scale = (double)((uint64_t)1 << classes);
    time_t begin = time(NULL);
    uint64_t steps = 0;
    while (difftime(time(NULL), begin) < seconds) {
        double phase = difftime(time(NULL), begin) / seconds;
        double temperature = 0.5 * pow(0.02 / 0.5, phase);
        for (int inner = 0; inner < 64; inner++) {
            int e = (int)(rng() % (uint32_t)E);
            uint8_t old = g[e], new = (uint8_t)(rng() % (uint32_t)classes);
            if (new == old) continue;
            g[e] = new;
            uint64_t next = score(elem, g, E, classes);
            steps++;
            double delta = ((double)next - (double)cur) / scale;
            if (delta >= 0 || uniform() < exp(delta / temperature)) {
                cur = next;
                if (cur > best) {
                    best = cur;
                    memcpy(keep, g, sizeof g);
                }
            } else g[e] = old;
        }
    }
    printf("heuristic, %d classes, %llu steps: ", classes, (unsigned long long)steps);
    print_value("found", best, classes);
    for (int ca = 0; ca < 2; ca++) {
        for (int cb = 0; cb < M; cb++) printf(" %d", keep[2 * cb + ca]);
        printf("\n");
    }
    return 0;
}

/* ---- all the partitions, without pruning ---- */

static int exhaust(void) {
    if (E > 14) {
        fprintf(stderr, "--exhaust is for at most 7 columns\n");
        return 2;
    }
    /* the tasks: the restricted-growth strings of the first `depth` elements */
    int depth = E < 6 ? E : 6;
    uint8_t (*tasks)[MAXE] = malloc((size_t)203 * MAXE);
    int ntasks = 0;
    {
        uint8_t b[MAXE];
        int top[MAXE + 1], j = 0;
        top[0] = 0;
        b[0] = 0;
        for (;;) {
            if (j == depth) {
                memcpy(tasks[ntasks++], b, MAXE);
                j--;
                b[j]++;
                continue;
            }
            if (b[j] > top[j]) {
                if (j == 0) break;
                j--;
                b[j]++;
                continue;
            }
            top[j + 1] = top[j] + (b[j] == top[j]);
            j++;
            b[j] = 0;
        }
    }
    uint64_t best = 0, reach = 0, partitions = 0;
    uint8_t first[MAXE];
    int first_n = 0;
    memset(first, 0, sizeof first);
    #pragma omp parallel for schedule(dynamic, 1)
    for (int t = 0; t < ntasks; t++) {
        uint8_t elem[MAXE], b[MAXE];
        int top[MAXE + 1];
        for (int e = 0; e < E; e++) elem[e] = (uint8_t)e;
        memcpy(b, tasks[t], MAXE);
        top[0] = 0;
        for (int j = 0; j < depth; j++) top[j + 1] = top[j] + (b[j] == top[j]);
        uint64_t mine = 0, mine_reach = 0, mine_count = 0;
        uint8_t mine_first[MAXE];
        int mine_n = 0;
        memset(mine_first, 0, sizeof mine_first);
        int j = depth;
        if (j < E) b[j] = 0;
        for (;;) {
            if (j == E) {
                int n = top[E];
                uint64_t v = score(elem, b, E, n) << (E - n);
                mine_count++;
                if (v > mine) {
                    mine = v;
                    mine_reach = 0;
                    memcpy(mine_first, b, MAXE);
                    mine_n = n;
                }
                mine_reach += v == mine;
                if (j == depth) break;
                j--;
                b[j]++;
                continue;
            }
            if (b[j] > top[j]) {
                if (j == depth) break;
                j--;
                b[j]++;
                continue;
            }
            top[j + 1] = top[j] + (b[j] == top[j]);
            j++;
            if (j < E) b[j] = 0;
        }
        #pragma omp critical
        {
            partitions += mine_count;
            if (mine > best) {
                best = mine;
                reach = 0;
                memcpy(first, mine_first, MAXE);
                first_n = mine_n;
            }
            if (mine == best) reach += mine_reach;
        }
    }
    free(tasks);
    printf("%llu partitions of %d elements; maximum of 2^(%d-n) sum best(x): %llu, reached by "
           "%llu partitions\n",
           (unsigned long long)partitions, E, E, (unsigned long long)best,
           (unsigned long long)reach);
    print_value("PROVED by exhaustion: the maximum value is", best, E);
    printf("one optimal partition (%d classes):\n", first_n);
    for (int ca = 0; ca < 2; ca++) {
        for (int cb = 0; cb < M; cb++) printf(" %d", first[2 * cb + ca]);
        printf("\n");
    }
    return 0;
}

/* ---- the symmetries ---- */

/* A permutation of the rows of HB that maps the set of columns to itself
   permutes the columns; so does nothing to best(x) but rename B's
   answers.  Exchanging A's two columns (ca) exchanges r0 and r1.  Both
   are permutations of the elements that keep the score of every
   partition.  sym[s][e] is the image of the element e, inv[s] the
   inverse permutation. */
static uint8_t (*sym)[MAXE], (*inv)[MAXE];
static int nsym;

static void build_symmetries(void) {
    int perm[MAXK], cap = 0;
    for (int r = 0; r < K; r++) perm[r] = r;
    for (;;) {
        int image[MAXM], ok = 1;
        for (int c = 0; c < M && ok; c++) {
            int mask = 0;
            for (int r = 0; r < K; r++)
                if (colbits[c] >> r & 1) mask |= 1 << perm[r];
            image[c] = -1;
            for (int d = 0; d < M; d++)
                if (colbits[d] == mask) image[c] = d;
            ok = image[c] >= 0;
        }
        if (ok) {
            if (nsym + 2 > cap) {
                cap = cap ? 2 * cap : 64;
                sym = realloc(sym, (size_t)cap * MAXE);
            }
            for (int swap = 0; swap < 2; swap++) {
                for (int e = 0; e < E; e++)
                    sym[nsym][e] = (uint8_t)(2 * image[e >> 1] + ((e & 1) ^ swap));
                nsym++;
            }
        }
        /* the next permutation of the rows in lexicographic order */
        int i = K - 2;
        while (i >= 0 && perm[i] > perm[i + 1]) i--;
        if (i < 0) break;
        int j = K - 1;
        while (perm[j] < perm[i]) j--;
        int t = perm[i];
        perm[i] = perm[j];
        perm[j] = t;
        for (int a = i + 1, b = K - 1; a < b; a++, b--) {
            t = perm[a];
            perm[a] = perm[b];
            perm[b] = t;
        }
    }
    /* distinct permutations of the rows may give the same one of the
       columns (never with distinct rows, but be safe): remove repeats */
    int kept = 0;
    for (int s = 0; s < nsym; s++) {
        int repeat = 0;
        for (int t = 0; t < kept && !repeat; t++) repeat = !memcmp(sym[s], sym[t], (size_t)E);
        if (!repeat) memmove(sym[kept++], sym[s], MAXE);
    }
    nsym = kept;
    inv = malloc((size_t)nsym * MAXE);
    for (int s = 0; s < nsym; s++)
        for (int e = 0; e < E; e++) inv[s][sym[s][e]] = (uint8_t)e;
}

/* The elements are placed in natural order.  With the first j placed:
   does some symmetry send the partial partition to one that comes
   earlier in the order of the search?  The image, as a restricted-growth
   string, is followed element by element as long as it is known.

   Validity.  If the answer is yes for the symmetry s at the element l,
   then for EVERY completion q of the partial partition, the string of
   s(q) agrees with the string of q before l and is smaller at l (the
   string of s(q) up to l only depends on classes of placed elements).
   So s(q) < q in lexicographic order, and s(q) has the same score.  The
   first partition of each orbit, in lexicographic order, is therefore
   never dropped by this rule, at any depth. */
static int image_is_earlier(const uint8_t *block, int j) {
    for (int s = 0; s < nsym; s++) {
        const uint8_t *back = inv[s];
        uint8_t rename[MAXE];
        int next = 0;
        if (back[0] >= j) continue;
        memset(rename, 255, sizeof rename);
        for (int l = 0; l < j; l++) {
            int from = back[l];
            if (from >= j) break; /* the image is not known there */
            if (rename[block[from]] == 255) rename[block[from]] = (uint8_t)next++;
            int v = rename[block[from]];
            if (v < block[l]) return 1;
            if (v > block[l]) break;
        }
    }
    return 0;
}

/* the number of symmetries that keep a complete partition */
static int stabilizer(const uint8_t *block) {
    int fixed = 0;
    for (int s = 0; s < nsym; s++) {
        uint8_t rename[MAXE];
        int next = 0, same = 1;
        memset(rename, 255, sizeof rename);
        for (int l = 0; l < E && same; l++) {
            int from = inv[s][l];
            if (rename[block[from]] == 255) rename[block[from]] = (uint8_t)next++;
            same = rename[block[from]] == block[l];
        }
        fixed += same;
    }
    return fixed;
}

/* ---- the frames (sub-hints) and their tables ---- */

/* A frame is a set S of columns of HB.  best_S(x) is best(x) when only
   the columns of S count.  For every partition and coloring, with cover
   the least number of frames a column is in,

       cover * best(x)  <=  sum over the frames S of best_S(x),

   because for the answers (r0, r1) that reach best(x), each column won
   is counted at least cover times on the right, each term on the right
   being at most its own maximum best_S(x).  best_S(x) only depends on
   the partition restricted to the elements of S.

   For every partition of the elements of every frame, the table holds
   F_S = 2^(e_S - n) * sum over the colorings of best_S (e_S elements, n
   classes: 2^(e_S) times the mean of best_S); and for every partial
   partition (a restricted-growth string on the first elements of the
   frame, in natural order), the maximum of F_S over its completions.

   The nodes of the tree of restricted-growth strings are numbered level
   by level, the children of a node being contiguous; the tree is the
   same for all frames. */
#define MAXF 64
#define MAXFE 14 /* elements of a frame: 7 columns */
static int nframes, cover, max_fe;
static uint32_t frame_mask[MAXF];
static int frame_e[MAXF];                 /* number of elements */
static uint8_t frame_elem[MAXF][MAXFE];   /* its elements, natural order */
static int frames_of[MAXE][MAXF], nframes_of[MAXE];
static uint32_t *base[MAXFE];             /* first child of a node */
static uint8_t *nblocks_of[MAXFE];        /* number of classes of a node */
static uint64_t count[MAXFE + 1];         /* nodes of a level */
static uint32_t *best[MAXF][MAXFE + 1];   /* max of F_S below a node */

static void build_tree(void) {
    nblocks_of[0] = malloc(1);
    nblocks_of[0][0] = 0;
    count[0] = 1;
    for (int t = 0; t < max_fe; t++) {
        base[t] = malloc(count[t] * sizeof(uint32_t));
        uint64_t next = 0;
        for (uint64_t i = 0; i < count[t]; i++) {
            base[t][i] = (uint32_t)next;
            next += (uint64_t)nblocks_of[t][i] + 1;
        }
        count[t + 1] = next;
        if (t + 1 < max_fe) {
            nblocks_of[t + 1] = malloc(next);
            for (uint64_t i = 0; i < count[t]; i++)
                for (int c = 0; c <= nblocks_of[t][i]; c++)
                    nblocks_of[t + 1][base[t][i] + (uint32_t)c] =
                        (uint8_t)(nblocks_of[t][i] + (c == nblocks_of[t][i]));
        }
    }
}

static void build_table(int f) {
    int ne = frame_e[f];
    for (int t = 0; t <= ne; t++) best[f][t] = malloc(count[t] * sizeof(uint32_t));
    int top = ne > 9 ? 9 : ne - 1;
    #pragma omp parallel for schedule(dynamic, 16)
    for (uint64_t root = 0; root < count[top]; root++) {
        /* rebuild the partial partition of the node `root` of level `top` */
        uint8_t block[MAXFE];
        uint64_t node = root;
        for (int t = top; t > 0; t--) {
            /* the parent is the last node of level t - 1 with base <= node */
            uint64_t lo = 0, hi = count[t - 1] - 1;
            while (lo < hi) {
                uint64_t mid = (lo + hi + 1) / 2;
                if (base[t - 1][mid] <= node) lo = mid; else hi = mid - 1;
            }
            block[t - 1] = (uint8_t)(node - base[t - 1][lo]);
            node = lo;
        }
        /* walk the subtree */
        uint64_t idx[MAXFE + 1];
        int nb[MAXFE + 1], choice[MAXFE + 1];
        idx[top] = root;
        nb[top] = nblocks_of[top][root];
        choice[top] = 0;
        int t = top;
        for (;;) {
            if (t == ne) {
                best[f][ne][idx[t]] =
                    (uint32_t)(score(frame_elem[f], block, ne, nb[t]) << (ne - nb[t]));
                t--;
                choice[t]++;
                continue;
            }
            if (choice[t] > nb[t]) {
                if (t == top) break;
                t--;
                choice[t]++;
                continue;
            }
            block[t] = (uint8_t)choice[t];
            idx[t + 1] = base[t][idx[t]] + (uint32_t)choice[t];
            nb[t + 1] = nb[t] + (choice[t] == nb[t]);
            t++;
            choice[t] = 0;
        }
    }
    for (int t = ne - 1; t >= 0; t--) {
        #pragma omp parallel for schedule(static)
        for (uint64_t i = 0; i < count[t]; i++) {
            uint32_t top_value = 0;
            for (int c = 0; c <= nblocks_of[t][i]; c++) {
                uint32_t v = best[f][t + 1][base[t][i] + (uint32_t)c];
                if (v > top_value) top_value = v;
            }
            best[f][t][i] = top_value;
        }
    }
}

/* FAMILY: masks of columns in hexadecimal, separated by commas; a mask
   preceded by `o` stands for all its images under the symmetries. */
static int add_frame(uint32_t mask) {
    for (int f = 0; f < nframes; f++)
        if (frame_mask[f] == mask) return 1;
    int ne = 2 * __builtin_popcount(mask);
    if (nframes == MAXF || ne > MAXFE || ne < 2 || mask >> M) return 0;
    frame_mask[nframes] = mask;
    frame_e[nframes] = ne;
    int n = 0;
    for (int e = 0; e < E; e++)
        if (mask >> (e >> 1) & 1) {
            frame_elem[nframes][n++] = (uint8_t)e;
            frames_of[e][nframes_of[e]++] = nframes;
        }
    if (ne > max_fe) max_fe = ne;
    nframes++;
    return 1;
}

static int make_frames(const char *family) {
    const char *p = family;
    while (*p) {
        int orbit = *p == 'o';
        if (orbit) p++;
        char *end;
        uint32_t mask = (uint32_t)strtoul(p, &end, 16);
        if (end == p || (*end && *end != ',')) return 0;
        if (orbit) {
            for (int s = 0; s < nsym; s++) {
                uint32_t image = 0;
                for (int c = 0; c < M; c++)
                    if (mask >> c & 1) image |= (uint32_t)1 << (sym[s][2 * c] >> 1);
                if (!add_frame(image)) return 0;
            }
        } else if (!add_frame(mask)) return 0;
        p = *end ? end + 1 : end;
    }
    cover = nframes;
    for (int c = 0; c < M; c++) {
        int in = 0;
        for (int f = 0; f < nframes; f++) in += (int)(frame_mask[f] >> c & 1);
        if (in < cover) cover = in;
    }
    if (nframes == 0) return 0;
    build_tree();
    for (int f = 0; f < nframes; f++) build_table(f);
    return 1;
}

static int frame_max(void) {
    for (int f = 0; f < nframes; f++) {
        printf("frame %x (%d columns): ", (unsigned)frame_mask[f], frame_e[f] / 2);
        uint64_t reach = 0;
        for (uint64_t i = 0; i < count[frame_e[f]]; i++)
            reach += best[f][frame_e[f]][i] == best[f][0][0];
        uint64_t den = ((uint64_t)1 << frame_e[f]) * (uint64_t)frame_e[f];
        printf("maximum %u/%llu = %.6f, reached by %llu partitions\n", best[f][0][0],
               (unsigned long long)den, (double)best[f][0][0] / (double)den,
               (unsigned long long)reach);
    }
    return 0;
}

/* ---- the search ---- */

typedef struct {
    uint8_t block[MAXE];
    int nblocks;
    int level[MAXF];          /* elements of the frame placed so far */
    uint32_t node[MAXF];      /* its node in the tree */
    int8_t local[MAXF][MAXE]; /* class of the partition -> class in the frame */
    uint64_t bound;           /* sum over the frames of 2^(E - e_S) max F_S */
} state;

typedef struct {
    uint64_t nodes, leaves, equal, above, orbit_equal, cut;
} counts;

static uint64_t target;    /* N */
static uint64_t threshold; /* cover * N: a node is dropped when bound <= threshold */
static int strict;         /* 0: drop when bound < threshold (keeps the equal ones) */
static int sym_depth;      /* the symmetries are used up to that many elements */
static int sample;

static void init_state(state *s) {
    memset(s, 0, sizeof *s);
    memset(s->local, -1, sizeof s->local);
    for (int f = 0; f < nframes; f++) s->bound += (uint64_t)best[f][0][0] << (E - frame_e[f]);
}

static void place(state *s, int j, int c) {
    s->block[j] = (uint8_t)c;
    if (c == s->nblocks) s->nblocks++;
    for (int k = 0; k < nframes_of[j]; k++) {
        int f = frames_of[j][k];
        int t = s->level[f];
        int lc = s->local[f][c];
        if (lc < 0) {
            lc = nblocks_of[t][s->node[f]];
            s->local[f][c] = (int8_t)lc;
        }
        int shift = E - frame_e[f];
        s->bound -= (uint64_t)best[f][t][s->node[f]] << shift;
        s->node[f] = base[t][s->node[f]] + (uint32_t)lc;
        s->level[f] = t + 1;
        s->bound += (uint64_t)best[f][t + 1][s->node[f]] << shift;
    }
}

static int dropped(const state *s) {
    return strict ? s->bound <= threshold : s->bound < threshold;
}

/* One more column.  With the elements of the first t columns placed
   (classes block[0 .. 2t-1], nb of them), the scores, for the sub-hint
   of the first t + 1 columns, of all the ways to place the two elements
   of the column t, at once.

   For a coloring x of the nb classes, let c(r0, r1) be the number of
   columns won among the first t, and for bits (y0, y1) given to the two
   elements of the column t,
       m[y0][y1] = max over (r0, r1) of c(r0, r1) + ((h[r0] and y0) or (h[r1] and y1)),
   h being the column t of HB: this is best(), for the first t + 1
   columns, of a coloring that extends x.  The bit of an element is the
   bit x_i of its class if the class is an old one, a fresh fair bit if
   the class is new.  With a = m[1][0] - m[0][0], b = m[0][1] - m[0][0]
   and d = m[1][1] - m[1][0] - m[0][1] + m[0][0],
       m[y0][y1] = m[0][0] + a y0 + b y1 + d y0 y1,
   so the sums over x of m[x_i][x_j] and of its means over fresh bits
   come from the sums over x of m[0][0], a, b, d, x_i a, x_i b, x_i x_j d.

   total[c0][c1] receives 2^(E - n) * sum over the colorings of best of
   the first t + 1 columns, n being the number of classes then, for
   c0 <= nb and c1 <= nb + (c0 == nb): the restricted-growth strings.
   (2^E times the mean of best: the same scale for every t.) */
static void next_column(const uint8_t *block, int nb, int t,
                        uint64_t total[MAXE + 1][MAXE + 2]) {
    uint32_t m0[MAXE], m1[MAXE];
    int64_t sa[MAXE], sb[MAXE], sd[MAXE][MAXE];
    int64_t t0 = 0, ta = 0, tb = 0, td = 0;
    uint32_t last = (uint32_t)1 << t;
    memset(m0, 0, sizeof m0);
    memset(m1, 0, sizeof m1);
    memset(sa, 0, sizeof sa);
    memset(sb, 0, sizeof sb);
    memset(sd, 0, sizeof sd);
    for (int e = 0; e < 2 * t; e++) {
        if (e & 1) m1[block[e]] |= (uint32_t)1 << (e >> 1);
        else m0[block[e]] |= (uint32_t)1 << (e >> 1);
    }
    uint32_t x0 = 0, x1 = 0;
    for (uint64_t g = 0;; g++) { /* Gray code over the colorings */
        uint32_t part0[MAXK], part1[MAXK];
        for (int r = 0; r < K; r++) {
            part0[r] = row[r] & x0;
            part1[r] = row[r] & x1;
        }
        /* top[u][v]: the maximum of c over the (r0, r1) with h[r0] = u, h[r1] = v */
        int top[2][2] = {{-1, -1}, {-1, -1}};
        for (int r0 = 0; r0 < K; r0++) {
            int u = (row[r0] & last) != 0;
            for (int r1 = 0; r1 < K; r1++) {
                int v = (row[r1] & last) != 0;
                int won = ones[part0[r0] | part1[r1]];
                if (won > top[u][v]) top[u][v] = won;
            }
        }
        int max0 = top[0][0] > top[0][1] ? top[0][0] : top[0][1]; /* h[r0] = 0 */
        int max1 = top[1][0] > top[1][1] ? top[1][0] : top[1][1]; /* h[r0] = 1 */
        int col0 = top[0][0] > top[1][0] ? top[0][0] : top[1][0]; /* h[r1] = 0 */
        int col1 = top[0][1] > top[1][1] ? top[0][1] : top[1][1]; /* h[r1] = 1 */
        int m00 = max0 > max1 ? max0 : max1;
        int m10 = max0 > max1 + 1 ? max0 : max1 + 1;
        int m01 = col0 > col1 + 1 ? col0 : col1 + 1;
        int rest = max1 > top[0][1] ? max1 : top[0][1]; /* h[r0] or h[r1] */
        int m11 = top[0][0] > rest + 1 ? top[0][0] : rest + 1;
        int a = m10 - m00, b = m01 - m00, dd = m11 - m10 - m01 + m00;
        uint64_t gray = g ^ (g >> 1); /* the classes with bit 1 */
        t0 += m00;
        ta += a;
        tb += b;
        td += dd;
        if (a | b | dd)
            for (uint64_t rest_i = gray; rest_i; rest_i &= rest_i - 1) {
                int i = __builtin_ctzll(rest_i);
                sa[i] += a;
                sb[i] += b;
                if (dd)
                    for (uint64_t rest_j = gray; rest_j; rest_j &= rest_j - 1)
                        sd[i][__builtin_ctzll(rest_j)] += dd;
            }
        if (g + 1 == (uint64_t)1 << nb) break;
        int bit = __builtin_ctzll(g + 1);
        x0 ^= m0[bit];
        x1 ^= m1[bit];
    }
    int shift = E - nb;
    for (int i = 0; i < nb; i++) {
        for (int j = 0; j < nb; j++) /* two old classes: bits x_i, x_j */
            total[i][j] = (uint64_t)(t0 + sa[i] + sb[j] + sd[i][j]) << shift;
        /* old class i, new class: the mean over y1 */
        total[i][nb] = (uint64_t)(2 * t0 + 2 * sa[i] + tb + sd[i][i]) << (shift - 1);
        /* new class, old class i: the mean over y0 */
        total[nb][i] = (uint64_t)(2 * t0 + 2 * sb[i] + ta + sd[i][i]) << (shift - 1);
    }
    /* the same new class: y0 = y1, the mean over it */
    total[nb][nb] = (uint64_t)(2 * t0 + ta + tb + td) << (shift - 1);
    /* two new classes: the mean over (y0, y1) */
    total[nb][nb + 1] = (uint64_t)(4 * t0 + 2 * ta + 2 * tb + td) << (shift - 2);
}

static void report_leaf(const uint8_t *block, int nblocks, uint64_t expected, counts *n) {
    static const uint8_t natural[MAXE] = {0,  1,  2,  3,  4,  5,  6,  7,  8,  9,
                                          10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
                                          20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
                                          30, 31, 32, 33, 34, 35, 36, 37, 38, 39};
    uint64_t total = score(natural, block, E, nblocks) << (E - nblocks);
    if (total != expected) {
        fprintf(stderr, "internal error: the two ways to score disagree\n");
        exit(3);
    }
    /* the first of its orbit only, to count the orbits once */
    int first = !image_is_earlier(block, E);
    uint64_t size = first ? (uint64_t)(nsym / stabilizer(block)) : 0;
    if (total > target) n->above++;
    else if (first) {
        n->equal++;
        n->orbit_equal += size;
    }
    if (!sample && (first || total > target)) {
        #pragma omp critical
        {
            printf("%s %llu, %d classes, orbit of %llu:", total > target ? "ABOVE" : "equal",
                   (unsigned long long)total, nblocks, (unsigned long long)size);
            for (int e = 0; e < E; e++) printf(" %d", block[e]);
            printf("\n");
        }
    }
}

/* Rule (c), the rest of the columns.  rest_max[t] is the maximum, over
   all the partitions of its elements, of the score of the sub-hint made
   of the columns t, ..., M - 1 (scaled to 2^E like everything; 0 for
   t = M; UINT64_MAX when it was not computed).  For a partition q that
   extends a partition p of the elements of the first t columns, as
   best <= best of the first t columns + best of the others,
       score(q) <= score of p for the first t columns + rest_max[t]. */
static uint64_t rest_max[MAXM + 1];

static uint64_t max_over_partitions(const uint8_t *elem, uint8_t *block, int count, int j,
                                    int nb) {
    if (j == count) return score(elem, block, count, nb) << (E - nb);
    uint64_t top = 0;
    for (int c = 0; c <= nb; c++) {
        block[j] = (uint8_t)c;
        uint64_t v = max_over_partitions(elem, block, count, j + 1, nb + (c == nb));
        if (v > top) top = v;
    }
    return top;
}

static void build_rest_max(void) {
    rest_max[M] = 0;
    for (int t = M - 1; t >= 0; t--) {
        uint8_t elem[MAXE], block[MAXE];
        int count = 2 * (M - t);
        if (count > 10) {
            rest_max[t] = UINT64_MAX;
            continue;
        }
        for (int i = 0; i < count; i++) elem[i] = (uint8_t)(2 * t + i);
        /* the score of a sub-hint is in units of 2^-n: to the scale 2^E */
        rest_max[t] = max_over_partitions(elem, block, count, 0, 0);
    }
}

/* The search from t columns placed on: the two elements of the column
   t are placed together, after the scores of the first t + 1 columns
   for all the ways to do so. */
static void search(state *s, int t, counts *n) {
    uint64_t total[MAXE + 1][MAXE + 2];
    int nb = s->nblocks, j = 2 * t;
    n->nodes++;
    next_column(s->block, nb, t, total);
    /* rule (c): dropped when total + rest_max[t + 1] < target (<= if
       strict), that is when total < limit */
    uint64_t rest = rest_max[t + 1];
    uint64_t limit = rest >= target + (uint64_t)strict ? 0 : target - rest + (uint64_t)strict;
    for (int c0 = 0; c0 <= nb; c0++) {
        int some = 0;
        for (int c1 = 0; c1 <= nb + (c0 == nb); c1++) some |= total[c0][c1] >= limit;
        if (!some) {
            n->cut += (uint64_t)(nb + 1 + (c0 == nb));
            continue;
        }
        state mid = *s;
        place(&mid, j, c0);
        if (dropped(&mid) || (j + 1 <= sym_depth && image_is_earlier(mid.block, j + 1))) continue;
        for (int c1 = 0; c1 <= mid.nblocks; c1++) {
            if (total[c0][c1] < limit) {
                n->cut++;
                continue;
            }
            if (t == M - 1) {
                uint8_t block[MAXE];
                memcpy(block, mid.block, MAXE);
                block[E - 1] = (uint8_t)c1;
                n->leaves++;
                if (total[c0][c1] >= target)
                    report_leaf(block, mid.nblocks + (c1 == mid.nblocks), total[c0][c1], n);
                continue;
            }
            state next = mid;
            place(&next, j + 1, c1);
            if (dropped(&next) ||
                (j + 2 <= sym_depth && image_is_earlier(next.block, j + 2)))
                continue;
            search(&next, t + 1, n);
        }
    }
}

/* the partial partitions at depth `depth` that survive, as tasks */
static uint8_t (*tasks)[MAXE];
static int ntasks, captasks;
static uint64_t nodes_at[MAXE + 1];

static void collect(const state *s, int j, int depth) {
    nodes_at[j]++;
    if (j == depth) {
        if (ntasks == captasks) {
            captasks = captasks ? 2 * captasks : 1024;
            tasks = realloc(tasks, (size_t)captasks * MAXE);
        }
        memcpy(tasks[ntasks++], s->block, MAXE);
        return;
    }
    for (int c = 0; c <= s->nblocks; c++) {
        state copy = *s;
        place(&copy, j, c);
        if (!dropped(&copy) && !(j + 1 <= sym_depth && image_is_earlier(copy.block, j + 1)))
            collect(&copy, j + 1, depth);
    }
}

static int prove(const char *checkpoint) {
    threshold = (uint64_t)cover * target;
    strict = getenv("HINT3_STRICT") != NULL;
    sym_depth = getenv("HINT3_SYM") ? atoi(getenv("HINT3_SYM")) : E;
    if (getenv("HINT3_SAMPLE")) sample = atoi(getenv("HINT3_SAMPLE"));
    int depth = getenv("HINT3_DEPTH") ? atoi(getenv("HINT3_DEPTH")) : 10;
    if (depth > E - 2) depth = E - 2;
    depth &= ~1;
    build_rest_max();
    printf("%d frames, each column in at least %d; %d symmetries, used on the first %d "
           "elements\n",
           nframes, cover, nsym, sym_depth);
    printf("target N = %llu: a partial partition is dropped when the frames sum to %s %llu\n",
           (unsigned long long)target, strict ? "at most" : "less than",
           (unsigned long long)threshold);
    state s;
    init_state(&s);
    printf("at the root the frames sum to %llu (%.6f per pair)\n", (unsigned long long)s.bound,
           (double)s.bound / (double)cover / (double)E / (double)((uint64_t)1 << E));
    collect(&s, 0, depth);
    printf("%d partial partitions of the first %d elements survive\n", ntasks, depth);
    counts *done = calloc((size_t)ntasks, sizeof(counts));
    char *is_done = calloc((size_t)ntasks, 1);
    int ndone = 0;
    FILE *out = NULL;
    if (checkpoint) {
        FILE *in = fopen(checkpoint, "r");
        if (in) {
            unsigned long long n, c, total, i, a, b, d, e, g, h;
            int st;
            if (fscanf(in, "target %llu cover %llu strict %d tasks %llu", &n, &c, &st, &total) !=
                    4 ||
                n != target || c != (unsigned long long)cover || st != strict ||
                total != (unsigned long long)ntasks) {
                fprintf(stderr, "the checkpoint is for another search\n");
                return 2;
            }
            while (fscanf(in, " task %llu %llu %llu %llu %llu %llu %llu", &i, &a, &b, &d, &e, &g,
                          &h) == 7)
                if (i < (unsigned long long)ntasks && !is_done[i]) {
                    is_done[i] = 1;
                    done[i] = (counts){a, b, d, e, g, h};
                    ndone++;
                }
            fclose(in);
            out = fopen(checkpoint, "a");
        } else {
            out = fopen(checkpoint, "w");
            if (out)
                fprintf(out, "target %llu cover %d strict %d tasks %d\n",
                        (unsigned long long)target, cover, strict, ntasks);
        }
        if (!out) {
            fprintf(stderr, "cannot write the checkpoint\n");
            return 2;
        }
        printf("checkpoint %s: %d tasks already done\n", checkpoint, ndone);
    }
    time_t begin = time(NULL);
    int finished = ndone;
    #pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < ntasks; i++) {
        if (is_done[i] || (sample && i % sample)) continue;
        state t;
        init_state(&t);
        for (int j = 0; j < depth; j++) place(&t, j, tasks[i][j]);
        counts n = {0, 0, 0, 0, 0, 0};
        search(&t, depth / 2, &n);
        #pragma omp critical
        {
            done[i] = n;
            finished++;
            if (out) {
                fprintf(out, "task %d %llu %llu %llu %llu %llu %llu\n", i,
                        (unsigned long long)n.nodes, (unsigned long long)n.leaves,
                        (unsigned long long)n.equal, (unsigned long long)n.above,
                        (unsigned long long)n.orbit_equal, (unsigned long long)n.cut);
                fflush(out);
            }
            if (finished % 1000 == 0)
                fprintf(stderr, "%d of %d tasks done, %ld s\n", finished, ntasks,
                        (long)(time(NULL) - begin));
        }
    }
    if (out) fclose(out);
    counts all = {0, 0, 0, 0, 0, 0};
    for (int i = 0; i < ntasks; i++) {
        all.nodes += done[i].nodes;
        all.leaves += done[i].leaves;
        all.equal += done[i].equal;
        all.above += done[i].above;
        all.orbit_equal += done[i].orbit_equal;
        all.cut += done[i].cut;
    }
    printf("nodes while the first %d elements were placed:", depth);
    for (int j = 0; j <= depth; j++) printf(" %llu", (unsigned long long)nodes_at[j]);
    printf("\nnodes after that (columns): %llu; dropped by the rule of the rest: %llu; "
           "complete partitions scored: %llu; %ld s\n",
           (unsigned long long)all.nodes, (unsigned long long)all.cut,
           (unsigned long long)all.leaves, (long)(time(NULL) - begin));
    uint64_t den = (uint64_t)E << E, d = gcd(target, den);
    if (sample) {
        printf("one task in %d was done: nothing is proved\n", sample);
        return 0;
    }
    if (all.above) {
        printf("NOT proved: %llu partitions above N were met\n", (unsigned long long)all.above);
        return 1;
    }
    printf("PROVED: for every partition (n classes), 2^(%d-n) * sum over the colorings of "
           "best(x) <= %llu,\n  i.e. value <= %llu/%llu = %llu/%llu = %.6f\n",
           E, (unsigned long long)target, (unsigned long long)target, (unsigned long long)den,
           (unsigned long long)(target / d), (unsigned long long)(den / d),
           (double)target / (double)den);
    if (strict)
        printf("(partial partitions that could only reach N were dropped: equality not "
               "examined)\n");
    else
        printf("equality: %llu orbits, %llu partitions in all\n", (unsigned long long)all.equal,
               (unsigned long long)all.orbit_equal);
    return 0;
}

static int selftest(void) {
    int bad = 0;
    for (int trial = 0; trial < 300; trial++) {
        uint8_t elem[MAXE], block[MAXE], rename[MAXE];
        int limit = 1 + (int)(rng() % 8), n = 0;
        memset(rename, 255, sizeof rename);
        for (int e = 0; e < E; e++) {
            int c = (int)(rng() % (uint32_t)limit);
            if (rename[c] == 255) rename[c] = (uint8_t)n++;
            elem[e] = (uint8_t)e;
            block[e] = rename[c];
        }
        if (score(elem, block, E, n) != score_by_definition(block, n)) bad++;
    }
    printf("score against the definition of hintc.c: %d failures (300 partitions)\n", bad);
    int bad_last = 0, leaves = 0;
    static uint64_t total[MAXE + 1][MAXE + 2];
    for (int trial = 0; trial < 60; trial++) {
        uint8_t elem[MAXE], block[MAXE];
        int limit = 1 + (int)(rng() % 9), nb = 0;
        for (int e = 0; e < E; e++) elem[e] = (uint8_t)e;
        int t = trial & 1 ? M - 1 : (int)(rng() % (uint32_t)M);
        for (int e = 0; e < 2 * t; e++) {
            int c = (int)(rng() % (uint32_t)(nb + 1));
            if (c >= limit) c = (int)(rng() % (uint32_t)limit);
            block[e] = (uint8_t)c;
            nb += c == nb;
        }
        next_column(block, nb, t, total);
        for (int c0 = 0; c0 <= nb; c0++)
            for (int c1 = 0; c1 <= nb + (c0 == nb); c1++) {
                block[2 * t] = (uint8_t)c0;
                block[2 * t + 1] = (uint8_t)c1;
                int top = c0 > c1 ? c0 : c1, n = top + 1 > nb ? top + 1 : nb;
                leaves++;
                if (score(elem, block, 2 * t + 2, n) << (E - n) != total[c0][c1]) bad_last++;
            }
    }
    printf("one more column at once against the score: %d failures (%d partitions)\n",
           bad_last, leaves);
    bad += bad_last;
    printf(bad ? "selftest: FAILED\n" : "selftest: ok\n");
    return bad != 0;
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IOLBF, 0);
    if (argc < 3 || !make_hint(argv[1])) {
        fprintf(stderr, "usage: hint3c HB --selftest | --anneal L SECONDS SEED | --exhaust\n");
        return 2;
    }
    printf("hint to B: %s, %d rows, %d columns:", argv[1], K, M);
    for (int c = 0; c < M; c++) printf(" %x", (unsigned)colbits[c]);
    printf("\n");
    if (!strcmp(argv[2], "--selftest")) return selftest();
    if (!strcmp(argv[2], "--anneal") && argc >= 6)
        return anneal(atoi(argv[3]), atof(argv[4]), strtoull(argv[5], NULL, 10));
    if (!strcmp(argv[2], "--exhaust")) return exhaust();
    build_symmetries();
    if (!strcmp(argv[2], "--frame-max") && argc >= 4) {
        if (!make_frames(argv[3])) return 2;
        return frame_max();
    }
    if (!strcmp(argv[2], "--prove") && argc >= 5) {
        target = strtoull(argv[3], NULL, 10);
        if (!make_frames(argv[4])) return 2;
        if (cover == 0) {
            fprintf(stderr, "some column is in no frame\n");
            return 2;
        }
        return prove(argc > 5 ? argv[5] : NULL);
    }
    return 2;
}
