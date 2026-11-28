/*
 * SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
 *
 * SPDX-License-Identifier: MIT
 */

/* N players: symmetric tables with the symbol "up".

   As many.c, but an entry of the table is a position below T or the
   symbol T, "up": forget the T lowest hats of all the stacks and play
   the same table on the hats above.  Each player decides alone.

   The win rate on infinite stacks follows from counts.  Let q_k be the
   probability that k given players all hit a black hat (q_0 = 1,
   q_N is the win rate; q_1 = 1/2).  Sorting the placements of the T
   lowest hats by the number j of the k players who go up, the others of
   the k hitting:

     q_k = (sum over j < k of c[k][j] q_j) / (2^(N T) - c[k][k]).

   The reset of Buhler et al. of a table by itself is the table with
   "up" where a stack seen is all white or all the stacks seen are all
   black.

   usage: manyup score N T < TABLE
          manyup reset N T < TABLE    (a table of many.c, with the "up" of the reset)
          manyup climb N T SECONDS SEED OUT [START|- [HOT COLD]]

   No input or output other than the standard streams and the files
   named. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define MAXN 12
static int N, T, S, R;          /* R = N - 1 */
static long long binom[64][MAXN + 2];
static long entries;
static unsigned char *tab;
static double fact[MAXN + 1];

static unsigned long long rng_state;
static unsigned long long rnd(void) {
    rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17;
    return rng_state;
}
static double uniform(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

/* the rank of a sorted multiset a[0] <= ... <= a[r-1] */
static long rank(const int *a, int r) {
    long x = 0;
    for (int i = 0; i < r; i++) x += (long)binom[a[i] + i][i + 1];
    return x;
}

typedef struct { double c[MAXN + 1][MAXN + 1]; } counts;

/* the players of the placement c[0] <= ... <= c[N-1]: how many go up,
   how many stay and hit; returns 0 with these numbers */
static void status(const int *c, int *nup, int *nhit) {
    int others[MAXN];
    int st = 0;
    *nup = *nhit = 0;
    for (int i = 0; i < N; i++) {
        if (i == 0 || c[i] != c[i - 1]) {       /* same stack, same answer */
            int k = 0;
            for (int j = 0; j < N; j++) if (j != i) others[k++] = c[j];
            int g = tab[rank(others, R)];
            st = g == T ? 2 : ((c[i] >> g) & 1);
        }
        if (st == 2) (*nup)++;
        else if (st == 1) (*nhit)++;
    }
}

/* the number of ways to deal the multiset c to N players */
static double ways(const int *c) {
    double w = fact[N];
    int run = 1;
    for (int i = 1; i <= N; i++) {
        if (i < N && c[i] == c[i - 1]) run++;
        else { w /= fact[run]; run = 1; }
    }
    return w;
}

/* add sign times what the placement c contributes: for k players chosen
   among the N, j of them up and the others hitting */
static void add(counts *t, const int *c, double sign) {
    int nup, nhit;
    status(c, &nup, &nhit);
    double w = sign * ways(c);
    for (int k = 1; k <= N; k++)
        for (int j = 0; j <= k && j <= nup; j++)
            if (k - j <= nhit)
                t->c[k][j] += w * (double)binom[nup][j] * (double)binom[nhit][k - j];
}

static void count_from(counts *t, int *c, int depth, int from) {
    if (depth == N) { add(t, c, 1.0); return; }
    for (int v = from; v < S; v++) { c[depth] = v; count_from(t, c, depth + 1, v); }
}
static void count(counts *t) { int c[MAXN] = {0}; memset(t, 0, sizeof *t); count_from(t, c, 0, 0); }

static double all_placements;
static double value(const counts *t) {
    double q[MAXN + 1];
    q[0] = 1;
    for (int k = 1; k <= N; k++) {
        double sub = (double)binom[N][k];
        double num = 0;
        for (int j = 0; j < k; j++) num += t->c[k][j] / sub * q[j];
        double den = all_placements - t->c[k][k] / sub;
        q[k] = den > 0.5 ? num / den : 0;
    }
    return q[N];
}

/* the wins that depend on the entry of the multiset k (sorted, R stacks) */
static void around(counts *t, const int *k, double sign) {
    int c[MAXN] = {0};
    for (int x = 0; x < S; x++) {
        int i = 0, j = 0, placed = 0;
        while (j < N) {
            if (!placed && (i == R || x <= k[i])) { c[j++] = x; placed = 1; }
            else c[j++] = k[i++];
        }
        add(t, c, sign);
    }
}

static void unrank_random(int *k) {
    for (int i = 0; i < R; i++) k[i] = (int)(rnd() % S);
    for (int i = 1; i < R; i++) {           /* insertion sort */
        int v = k[i], j = i - 1;
        while (j >= 0 && k[j] > v) { k[j + 1] = k[j]; j--; }
        k[j + 1] = v;
    }
}

static int read_table(FILE *f) {
    int n, t;
    if (fscanf(f, "%d %d", &n, &t) != 2 || n != N || t != T) return 0;
    for (long i = 0; i < entries; i++) {
        int ch;
        do ch = fgetc(f); while (ch == '\n' || ch == ' ' || ch == '\r');
        if (ch < '0' || ch > '0' + T) return 0;
        tab[i] = (unsigned char)(ch - '0');
    }
    return 1;
}

static void save(const char *path, const unsigned char *t) {
    char tmp[4096];
    snprintf(tmp, sizeof tmp, "%s.tmp", path);
    FILE *f = fopen(tmp, "w");
    if (!f) { perror(tmp); exit(1); }
    fprintf(f, "%d %d\n", N, T);
    for (long i = 0; i < entries; i++) fputc('0' + t[i], f);
    fputc('\n', f);
    fclose(f);
    rename(tmp, path);
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: many score|climb N T ...\n"); return 1; }
    N = atoi(argv[2]); T = atoi(argv[3]);
    if (N < 3 || N > MAXN || T < 1 || T > 5) return 1;
    S = 1 << T; R = N - 1;
    for (int n = 0; n < 64; n++)
        for (int k = 0; k <= MAXN + 1; k++)
            binom[n][k] = k == 0 ? 1 : (n == 0 ? 0 : binom[n - 1][k - 1] + binom[n - 1][k]);
    fact[0] = 1;
    for (int i = 1; i <= MAXN; i++) fact[i] = fact[i - 1] * i;
    entries = (long)binom[S + R - 1][R];
    tab = malloc((size_t)entries);
    all_placements = pow(2.0, (double)N * T);
    static counts cur, trial;
    if (!strcmp(argv[1], "score")) {
        if (!read_table(stdin)) { fprintf(stderr, "not a table for %d players on %d hats\n", N, T); return 1; }
        count(&cur);
        for (int k = 1; k <= N; k++) {
            printf("k = %d:", k);
            for (int j = 0; j <= k; j++) printf(" %.0f", cur.c[k][j] / (double)binom[N][k]);
            printf("\n");
        }
        printf("value %.9f\n", value(&cur));
        return 0;
    }
    if (!strcmp(argv[1], "reset")) {
        if (!read_table(stdin)) return 1;
        int k[MAXN];
        /* all the multisets of R stacks, in turn */
        for (int i = 0; i < R; i++) k[i] = 0;
        for (;;) {
            int white = k[0] == 0, black = k[0] == S - 1;
            if (white || black) tab[rank(k, R)] = (unsigned char)T;
            int i = R - 1;
            while (i >= 0 && k[i] == S - 1) i--;
            if (i < 0) break;
            int v = k[i] + 1;
            for (; i < R; i++) k[i] = v;
        }
        printf("%d %d\n", N, T);
        for (long i = 0; i < entries; i++) putchar('0' + tab[i]);
        putchar('\n');
        return 0;
    }
    if (strcmp(argv[1], "climb") || argc < 7) return 1;
    double seconds = atof(argv[4]);
    rng_state = 0x9E3779B97F4A7C15ULL ^ (unsigned long long)atoll(argv[5]) * 0xD1B54A32D192ED03ULL;
    const char *out_path = argv[6];
    double hot = argc > 9 ? atof(argv[8]) : 3.0, cold = argc > 9 ? atof(argv[9]) : 0.15;
    if (argc > 7 && strcmp(argv[7], "-")) {
        FILE *f = fopen(argv[7], "r");
        if (!f || !read_table(f)) { fprintf(stderr, "START is not a table\n"); return 1; }
        fclose(f);
    } else {
        for (long i = 0; i < entries; i++) tab[i] = (unsigned char)(rnd() % (T + 1));
    }
    count(&cur);
    double current = value(&cur), best = current;
    unsigned char *best_tab = malloc((size_t)entries);
    memcpy(best_tab, tab, (size_t)entries);
    fprintf(stderr, "%ld entries; start: value %.9f\n", entries, current);
    time_t begin = time(NULL), saved = begin;
    int dirty = 1;
    const unsigned long long cycle = 2000000ULL;
    for (unsigned long long step = 0;; step++) {
        if ((step & 1023) == 0) {
            time_t now = time(NULL);
            if (dirty && now - saved >= 60) { save(out_path, best_tab); saved = now; dirty = 0; }
            if (difftime(now, begin) >= seconds) break;
        }
        double phase = (double)(step % cycle) / (double)cycle;
        double temperature = hot * pow(cold / hot, phase);
        int k[MAXN];
        unrank_random(k);
        long idx = rank(k, R);
        int old = tab[idx], new_ = (old + 1 + (int)(rnd() % T)) % (T + 1);
        trial = cur;
        around(&trial, k, -1.0);
        tab[idx] = (unsigned char)new_;
        around(&trial, k, 1.0);
        double next = value(&trial);
        /* a move is judged in wins per way to deal, as in many.c */
        double delta = (next - current) * all_placements / fact[N] * 24.0;
        if (delta >= 0 || uniform() < exp(delta / temperature)) {
            current = next;
            cur = trial;
            if (current > best + 1e-13) {
                best = current;
                memcpy(best_tab, tab, (size_t)entries);
                dirty = 1;
                fprintf(stderr, "%6.0fs step %llu: value %.9f\n",
                        difftime(time(NULL), begin), step, best);
            }
        } else {
            tab[idx] = (unsigned char)old;
        }
    }
    memcpy(tab, best_tab, (size_t)entries);
    count(&cur);
    fprintf(stderr, "best: value %.9f (recount %.9f)\n", best, value(&cur));
    save(out_path, best_tab);
    return 0;
}
