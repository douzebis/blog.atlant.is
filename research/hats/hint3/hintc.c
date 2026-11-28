/*
 * SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
 *
 * SPDX-License-Identifier: MIT
 */

/* Three players: the hint game of Buhler et al. with hints to A and B
   and none to C, explored by a search over C's plans.

   A's stack is one of the mA columns of a matrix (kA kinds of levels),
   B's one of the mB columns of another; C has fair hats.  C sees the two
   columns and points at one of L levels of his own stack: a map g from
   the mA * mB pairs to {0..L-1}.  For each of the 2^L colorings x of
   these levels, B (who sees A's column and x) and A (who sees B's column
   and x) answer as well as possible: B's answers are enumerated
   (kB^mA), and A's best answer is then found column by column.

   The value of C's plan is the mean over x of the best number of pairs
   of columns won, divided by mA * mB.  The best value over all plans of
   C (L up to mA * mB) is an upper bound on V_3; this program only finds
   plans of C by annealing, so its output is a LOWER estimate of that
   upper bound: it says which hints are worth an exhaustive search.

   usage: hintc HINT_A HINT_B L SECONDS SEED
   hints: I2, W4, W4h (4 of the 6 columns), A3, A3h (7 columns, one of
   each pair), W6, D10 (6 rows, the 10 blocks of the 2-(6,3,2) design)

   No input or output other than the standard streams. */

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXM 20
#define MAXK 8

typedef struct {
    int k, m;
    int bit[MAXK][MAXM];
} hint;

static void weight(hint *h, int rows) {
    h->k = rows;
    h->m = 0;
    for (int s = 0; s < (1 << rows); s++) {
        if (__builtin_popcount((unsigned)s) != rows / 2) continue;
        for (int r = 0; r < rows; r++) h->bit[r][h->m] = (s >> r) & 1;
        h->m++;
    }
}

static void affine3(hint *h, int half) {
    h->k = 8;
    h->m = 0;
    for (int v = 1; v < 8; v++)
        for (int c = 0; c < (half ? 1 : 2); c++) {
            for (int x = 0; x < 8; x++) h->bit[x][h->m] = (__builtin_popcount((unsigned)(v & x)) + c) & 1;
            h->m++;
        }
}

static int make(hint *h, const char *name) {
    if (!strcmp(name, "I2")) weight(h, 2);
    else if (!strcmp(name, "W4")) weight(h, 4);
    else if (!strcmp(name, "W6")) weight(h, 6);
    else if (!strcmp(name, "A3")) affine3(h, 0);
    else if (!strcmp(name, "A3h")) affine3(h, 1);
    else if (!strcmp(name, "W4h")) {
        /* 1100, 0011, 1010, 0101: columns still balanced */
        static const int cols[4] = {3, 12, 5, 10};
        h->k = 4;
        h->m = 4;
        for (int c = 0; c < 4; c++)
            for (int r = 0; r < 4; r++) h->bit[r][c] = (cols[c] >> r) & 1;
    } else if (!strcmp(name, "D10")) {
        /* the ten blocks of the 2-(6,3,2) design, as sets of rows */
        static const int cols[10] = {0x31, 0x0b, 0x26, 0x16, 0x0d, 0x38, 0x2c, 0x1a, 0x15, 0x23};
        h->k = 6;
        h->m = 10;
        for (int c = 0; c < 10; c++)
            for (int r = 0; r < 6; r++) h->bit[r][c] = (cols[c] >> r) & 1;
    } else return 0;
    return 1;
}

static hint HA, HB;
static int L;
static int g[MAXM][MAXM];

/* the sum over the colorings of the best number of pairs won */
static long long value(void) {
    long long total = 0;
    int answers = 1;
    for (int i = 0; i < HA.m; i++) answers *= HB.k;
    for (int x = 0; x < (1 << L); x++) {
        int best = 0;
        for (int code = 0; code < answers; code++) {
            /* B's answer to A's column ca: the digit ca of code */
            int rb[MAXM], rest = code;
            for (int ca = 0; ca < HA.m; ca++) { rb[ca] = rest % HB.k; rest /= HB.k; }
            int won = 0;
            for (int cb = 0; cb < HB.m; cb++) {
                int top = 0;
                for (int ra = 0; ra < HA.k; ra++) {
                    int n = 0;
                    for (int ca = 0; ca < HA.m; ca++)
                        n += HA.bit[ra][ca] & HB.bit[rb[ca]][cb] & (x >> g[ca][cb]);
                    if (n > top) top = n;
                }
                won += top;
            }
            if (won > best) best = won;
        }
        total += best;
    }
    return total;
}

static unsigned long long state;
static double uniform(void) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return (double)(state >> 11) / 9007199254740992.0;
}

int main(int argc, char **argv) {
    if (argc < 6 || !make(&HA, argv[1]) || !make(&HB, argv[2])) return 2;
    L = atoi(argv[3]);
    double seconds = atof(argv[4]);
    state = 0x9E3779B97F4A7C15ULL ^ (strtoull(argv[5], NULL, 10) * 0xD1B54A32D192ED03ULL);
    for (int i = 0; i < 20; i++) uniform();
    for (int a = 0; a < HA.m; a++)
        for (int b = 0; b < HB.m; b++) g[a][b] = (int)(uniform() * L);
    long long cur = value(), best = cur;
    int keep[MAXM][MAXM];
    memcpy(keep, g, sizeof g);
    double scale = (double)(1 << L);
    time_t begin = time(NULL);
    long long steps = 0;
    while (difftime(time(NULL), begin) < seconds) {
        double phase = difftime(time(NULL), begin) / seconds;
        double temperature = 0.5 * pow(0.02 / 0.5, phase);
        int a = (int)(uniform() * HA.m), b = (int)(uniform() * HB.m);
        int old = g[a][b], new = (int)(uniform() * L);
        if (new == old) continue;
        g[a][b] = new;
        long long next = value();
        steps++;
        double delta = (double)(next - cur) / scale;
        if (delta >= 0 || uniform() < exp(delta / temperature)) {
            cur = next;
            if (cur > best) { best = cur; memcpy(keep, g, sizeof g); }
        } else g[a][b] = old;
    }
    long long den = (long long)(1 << L) * HA.m * HB.m;
    printf("%s %s, C on %d levels: %lld / %lld = %.6f after %lld steps (89/256 = 0.347656)\n",
           argv[1], argv[2], L, best, den, (double)best / (double)den, steps);
    for (int a = 0; a < HA.m; a++) {
        for (int b = 0; b < HB.m; b++) printf(" %d", keep[a][b]);
        printf("\n");
    }
    return 0;
}
