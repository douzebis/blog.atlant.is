/*
 * SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
 *
 * SPDX-License-Identifier: MIT
 */

/* Three players: tables with the symbol "up".

   A table on T hats gives, for the T lowest hats u and v of the two
   stacks seen (in the order of the players), a position below T or the
   symbol T, "up": forget the T lowest hats of the three stacks and play
   the same table on the hats above.  The reset of Buhler et al. of a
   table by itself, again and again, is the case where "up" stands at
   u = 0, at v = 0 and at u = v = all black.

   The win rate v of the strategy on infinite stacks follows from counts
   over the 8^T placements of the lowest hats.  A player who goes up
   alone hits a black hat with probability 1/2 whatever the others do;
   two players who go up while the third stays hit black hats together
   with the probability d of their pair, which obeys an equation of the
   same kind:

     d_pair = (A_pair + B_pair / 2) / (8^T - R_pair)
     v = (A + B / 2 + sum over the pairs of C_pair d_pair) / (8^T - R)

   A: nobody goes up and all hit; B: one goes up, the two others hit;
   C_pair: the pair goes up, the third hits; R: all go up; A_pair: both
   stay and hit; B_pair: one of the two goes up, the other hits;
   R_pair: both go up.

   usage: up score T < TABLE
          up climb T SECONDS SEED OUT [START|- [HOT COLD]]
          up reset T < TABLE     (write TABLE with the "up" of the reset)

   A table is 2^T lines of 2^T digits (line u, column v).  No input or
   output other than the standard streams and the files named. */

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXT 8
#define MAXP (1 << MAXT)

static int T, P;
static unsigned char f[MAXP][MAXP];
/* counts: cnt[0..3] = A, B, R, unused; pair p in 0..2 (AB, AC, BC):
   C[p], pA[p], pB[p], pR[p] */
static long long A, B, R, C[3], pA[3], pB[3], pR[3];

static inline void triple(int a, int b, int c, int sign) {
    int g[3] = {f[b][c], f[a][c], f[a][b]};
    int s[3] = {a, b, c};
    int up[3], hit[3];
    for (int i = 0; i < 3; i++) {
        up[i] = g[i] == T;
        hit[i] = up[i] ? 0 : (s[i] >> g[i]) & 1;
    }
    int n = up[0] + up[1] + up[2];
    int all = 1;
    for (int i = 0; i < 3; i++)
        if (!up[i] && !hit[i]) all = 0;
    if (n == 3)
        R += sign;
    else if (all) {
        if (n == 0)
            A += sign;
        else if (n == 1)
            B += sign;
        else
            C[up[0] ? (up[1] ? 0 : 1) : 2] += sign;
    }
    static const int pi[3] = {0, 0, 1}, pj[3] = {1, 2, 2};
    for (int p = 0; p < 3; p++) {
        int i = pi[p], j = pj[p];
        if (up[i] && up[j])
            pR[p] += sign;
        else if (up[i])
            pB[p] += sign * hit[j];
        else if (up[j])
            pB[p] += sign * hit[i];
        else
            pA[p] += sign * (hit[i] & hit[j]);
    }
}

static void around(int u, int v, int sign) {
    for (int x = 0; x < P; x++) triple(x, u, v, sign);
    for (int x = 0; x < P; x++)
        if (x != u) triple(u, x, v, sign);
    for (int x = 0; x < P; x++)
        if (x != v) triple(u, v, x, sign);
}

static void count_all(void) {
    A = B = R = 0;
    for (int p = 0; p < 3; p++) C[p] = pA[p] = pB[p] = pR[p] = 0;
    for (int a = 0; a < P; a++)
        for (int b = 0; b < P; b++)
            for (int c = 0; c < P; c++) triple(a, b, c, 1);
}

static double value(void) {
    double all = (double)P * P * P;
    if (R >= (long long)all) return 0;
    double num = A + B / 2.0;
    for (int p = 0; p < 3; p++) {
        if (C[p] == 0) continue;
        if (pR[p] >= (long long)all) continue;
        num += C[p] * (pA[p] + pB[p] / 2.0) / (all - pR[p]);
    }
    return num / (all - R);
}

static int read_table(FILE *in) {
    char line[4 * MAXP];
    for (int u = 0; u < P; u++) {
        do {
            if (!fgets(line, sizeof line, in)) return 0;
        } while (line[0] == '#' || line[0] == '\n');
        for (int v = 0; v < P; v++) {
            int d = line[v] - '0';
            if (d < 0 || d > T) return 0;
            f[u][v] = (unsigned char)d;
        }
    }
    return 1;
}

static void write_table(FILE *out) {
    for (int u = 0; u < P; u++) {
        for (int v = 0; v < P; v++) fputc('0' + f[u][v], out);
        fputc('\n', out);
    }
}

static void report(FILE *out) {
    fprintf(out, "A %lld B %lld R %lld;", A, B, R);
    for (int p = 0; p < 3; p++)
        fprintf(out, " pair %d: C %lld A %lld B %lld R %lld;", p, C[p], pA[p], pB[p], pR[p]);
    fprintf(out, " value %.9f\n", value());
}

static unsigned long long state;
static double uniform(void) {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return (double)(state >> 11) / 9007199254740992.0;
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    T = atoi(argv[2]);
    if (T < 1 || T > MAXT) return 2;
    P = 1 << T;
    if (!strcmp(argv[1], "score")) {
        if (!read_table(stdin)) return 1;
        count_all();
        report(stdout);
        return 0;
    }
    if (!strcmp(argv[1], "reset")) {
        if (!read_table(stdin)) return 1;
        for (int u = 0; u < P; u++)
            for (int v = 0; v < P; v++)
                if (u == 0 || v == 0 || (u == P - 1 && v == P - 1)) f[u][v] = (unsigned char)T;
        write_table(stdout);
        return 0;
    }
    if (strcmp(argv[1], "climb") || argc < 6) return 2;
    double seconds = atof(argv[3]);
    state = 0x9E3779B97F4A7C15ULL ^ (strtoull(argv[4], NULL, 10) * 0xD1B54A32D192ED03ULL);
    for (int i = 0; i < 20; i++) uniform();
    const char *outname = argv[5];
    if (argc > 6 && strcmp(argv[6], "-")) {
        FILE *in = fopen(argv[6], "r");
        if (!in || !read_table(in)) return 1;
        fclose(in);
    } else {
        for (int u = 0; u < P; u++)
            for (int v = 0; v < P; v++) f[u][v] = (unsigned char)(uniform() * (T + 1));
    }
    double hot = argc > 8 ? atof(argv[7]) : 3.0, cold = argc > 8 ? atof(argv[8]) : 0.1;
    double all = (double)P * P * P;
    count_all();
    double cur = value(), best = cur;
    fprintf(stderr, "start: value %.9f\n", cur);
    static unsigned char keep[MAXP][MAXP];
    memcpy(keep, f, sizeof f);
    clock_t t0 = clock();
    double phase = 0;
    for (long long step = 0;; step++) {
        if ((step & 1023) == 0) {
            phase = (double)(clock() - t0) / CLOCKS_PER_SEC / seconds;
            if (phase >= 1) break;
        }
        double temperature = hot * pow(cold / hot, phase);
        int u = (int)(uniform() * P), v = (int)(uniform() * P);
        unsigned char old = f[u][v], new = (unsigned char)(uniform() * (T + 1));
        if (new == old) continue;
        around(u, v, -1);
        f[u][v] = new;
        around(u, v, 1);
        double next = value();
        double delta = (next - cur) * all;
        if (delta >= 0 || uniform() < exp(delta / temperature)) {
            cur = next;
            if (cur > best + 1e-13) {
                best = cur;
                memcpy(keep, f, sizeof f);
                fprintf(stderr, "%6.0fs step %lld: value %.9f\n", phase * seconds, step, best);
            }
        } else {
            around(u, v, -1);
            f[u][v] = old;
            around(u, v, 1);
        }
    }
    memcpy(f, keep, sizeof f);
    count_all();
    fprintf(stderr, "best: ");
    report(stderr);
    FILE *out = fopen(outname, "w");
    if (!out) return 1;
    write_table(out);
    fclose(out);
    return 0;
}
