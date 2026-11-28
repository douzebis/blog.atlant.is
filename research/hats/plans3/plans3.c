/*
 * SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
 *
 * SPDX-License-Identifier: MIT
 */

/* Three players, a table for each player.

   The searches of Buhler et al. and ours use one symmetric table for
   the three players.  Here player A has a table fa[b][c], player B a
   table fb[a][c] and player C a table fc[a][b], on T hats, with no
   symmetry asked.  The program counts the wins and looks for better
   plans by annealing.  With SHARED = 1 the three players use one table
   f[u][v] (u, v in the order of the players), not necessarily symmetric.

   usage: plans3 climb T SECONDS SEED SHARED OUT [HOT COLD]

   The result is written to OUT: three tables of 2^T lines of 2^T
   digits, separated by empty lines.  The limit printed is that of the
   reset, (W - 1) / (8^T - 3 2^T - 2), which holds for any blind plan
   (`winsN_reset` in formal/hats/Hats/Players.lean).  No input or output
   other than the standard streams and the file named. */

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXT 6
#define MAXP (1 << MAXT)

static int T, P, shared;
static unsigned char f[3][MAXP][MAXP];

static inline int win(int a, int b, int c) {
    return (a >> f[0][b][c]) & (b >> f[1][a][c]) & (c >> f[2][a][b]) & 1;
}

static long long count_all(void) {
    long long w = 0;
    for (int a = 0; a < P; a++)
        for (int b = 0; b < P; b++)
            for (int c = 0; c < P; c++) w += win(a, b, c);
    return w;
}

/* the wins among the placements that read the entry (u, v) of table k */
static int around_one(int k, int u, int v) {
    int w = 0;
    for (int x = 0; x < P; x++)
        w += k == 0 ? win(x, u, v) : k == 1 ? win(u, x, v) : win(u, v, x);
    return w;
}

/* the same for a shared table: the three readings, each placement once */
static int around_shared(int u, int v) {
    int w = 0;
    for (int x = 0; x < P; x++) w += win(x, u, v);
    for (int x = 0; x < P; x++)
        if (x != u) w += win(u, x, v);
    for (int x = 0; x < P; x++)
        if (x != v) w += win(u, v, x);
    return w;
}

static unsigned long long state;
static double uniform(void) {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return (double)(state >> 11) / 9007199254740992.0;
}

int main(int argc, char **argv) {
    if (argc < 7 || strcmp(argv[1], "climb")) return 2;
    T = atoi(argv[2]);
    if (T < 2 || T > MAXT) return 2;
    P = 1 << T;
    double seconds = atof(argv[3]);
    state = 0x9E3779B97F4A7C15ULL ^ (strtoull(argv[4], NULL, 10) * 0xD1B54A32D192ED03ULL);
    for (int i = 0; i < 20; i++) uniform();
    shared = atoi(argv[5]);
    double hot = argc > 8 ? atof(argv[7]) : 2.0, cold = argc > 8 ? atof(argv[8]) : 0.15;
    for (int u = 0; u < P; u++)
        for (int v = 0; v < P; v++) {
            for (int k = 0; k < 3; k++) f[k][u][v] = (unsigned char)(uniform() * T);
            if (shared) f[1][u][v] = f[2][u][v] = f[0][u][v];
        }
    long long cur = count_all(), best = cur;
    static unsigned char keep[3][MAXP][MAXP];
    memcpy(keep, f, sizeof f);
    double denom = (double)P * P * P - 3.0 * P - 2.0;
    time_t begin = time(NULL);
    const long long cycle = 4000000;
    for (long long step = 0;; step++) {
        if ((step & 4095) == 0 && difftime(time(NULL), begin) >= seconds) break;
        double phase = (double)(step % cycle) / (double)cycle;
        double temperature = hot * pow(cold / hot, phase);
        int k = shared ? 0 : (int)(uniform() * 3);
        int u = (int)(uniform() * P), v = (int)(uniform() * P);
        unsigned char old = f[k][u][v];
        unsigned char new = (unsigned char)((old + 1 + (int)(uniform() * (T - 1))) % T);
        int before = shared ? around_shared(u, v) : around_one(k, u, v);
        f[k][u][v] = new;
        if (shared) f[1][u][v] = f[2][u][v] = new;
        int delta = (shared ? around_shared(u, v) : around_one(k, u, v)) - before;
        if (delta >= 0 || uniform() < exp(delta / temperature)) {
            cur += delta;
            if (cur > best) {
                best = cur;
                memcpy(keep, f, sizeof f);
            }
        } else {
            f[k][u][v] = old;
            if (shared) f[1][u][v] = f[2][u][v] = old;
        }
    }
    memcpy(f, keep, sizeof f);
    long long recount = count_all();
    printf("T = %d, %s: best %lld wins (recount %lld) out of %.0f; limit of the resets %.6f\n", T,
           shared ? "one table" : "three tables", best, recount, (double)P * P * P,
           (double)(recount - 1) / denom);
    FILE *out = fopen(argv[6], "w");
    if (!out) return 1;
    for (int k = 0; k < 3; k++) {
        for (int u = 0; u < P; u++) {
            for (int v = 0; v < P; v++) fputc('0' + f[k][u][v], out);
            fputc('\n', out);
        }
        fputc('\n', out);
    }
    fclose(out);
    return recount == best ? 0 : 3;
}
