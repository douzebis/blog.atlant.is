/*
 * SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
 *
 * SPDX-License-Identifier: MIT
 */

/* Two players: a search in the space of level-one Fourier coefficients.

   For a strategy f on n hats let c[a][j] be the mean, over the stacks x,
   of [f(x) = j] times (+1 if hat a of x is black, -1 if white).  Then
   (Heilman and Tamuz, arXiv:2503.09042, for two strategies) the win rate
   of f played by both players is

     (1 + W) / 4,   W = sum over a, j of c[a][j] c[j][a].

   A move changes f at one stack and updates the n by n matrix, so that
   a step costs n^2 operations whatever the number 2^n of stacks.

   usage: level1 N MODE STEPS
   MODE 1: maximize W (the game).  MODE 0: maximize the sum of the
   squares c[a][j]^2, the bound that the Cauchy-Schwarz inequality gives
   for W.  The program prints the best value found, times 4^n, as an
   integer.  No input, no output other than standard output. */

#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define MAXN 14
static int n, N, f[1 << MAXN];
static long long m[MAXN][MAXN]; /* m[a][j] = sum_x 1_{f=j} chi_a(x) */
static unsigned long long st = 88172645463325252ULL;
static double uni(void){ st^=st<<13; st^=st>>7; st^=st<<17; return (double)(st>>11)/9007199254740992.0; }
static long long obj(int mode){ long long s=0; for(int a=0;a<n;a++) for(int j=0;j<n;j++) s += mode ? m[a][j]*m[j][a] : m[a][j]*m[a][j]; return s; }
int main(int argc,char**argv){ if(argc<4) return 2; n=atoi(argv[1]); int mode=atoi(argv[2]); long long steps=atoll(argv[3]); N=1<<n;
  long long best=0;
  for(int rep=0;rep<8;rep++){
    for(int a=0;a<n;a++) for(int j=0;j<n;j++) m[a][j]=0;
    for(int x=0;x<N;x++){ f[x]=(int)(uni()*n); for(int a=0;a<n;a++) m[a][f[x]] += ((x>>a)&1)?1:-1; }
    long long cur=obj(mode);
    for(long long s=0;s<steps;s++){ double T=0.3*N*pow(0.001,(double)s/steps);
      int x=(int)(uni()*N), o=f[x], w=(int)(uni()*n); if(w==o) continue;
      for(int a=0;a<n;a++){ int c=((x>>a)&1)?1:-1; m[a][o]-=c; m[a][w]+=c; }
      long long nx=obj(mode);
      if(nx>=cur || uni()<exp((double)(nx-cur)/T)){ cur=nx; f[x]=w; if(cur>best) best=cur; }
      else for(int a=0;a<n;a++){ int c=((x>>a)&1)?1:-1; m[a][o]+=c; m[a][w]-=c; } }
  }
  printf("n=%d %s: best %lld / 4^n = %.6f  (W; U = (1+W)/4 = %.6f)\n", n, mode?"tr(c^2)":"|c|^2", best, (double)best/((double)N*N), (1+(double)best/((double)N*N))/4);
  return 0; }
