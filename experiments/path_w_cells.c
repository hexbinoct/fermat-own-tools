/* Path W: a certificate for division with remainder in the six-component numbers at 13.

   The numbers are whole-number combinations of t_k = z^k + z^-k, k = 1..6, z a 13th root of
   unity. T(d) = 13*sum(d_k^2) - 2*(sum d_k)^2 is the sum of the squares of the six real values;
   T < 6 gives |norm| < 1. Multiplying by a unit does not change the norm. So a point t of the
   unit cube is settled by a unit u and a lattice point q with T(u*t - q) < 6.

   This program covers the cube by cells, halving where needed. A cell (side 1/(base*2^L)) is a leaf if
   one unit u and one lattice point q give T(u*c - q) < 6 at all 64 corners c; T is convex, so
   then on the whole cell. It prints how many leaves there are at each level and with which
   units. With an argument "dump" it writes the leaves, one per line:
       L  j1..j6  unit-index  q1..q6

   cc -O2 -o /tmp/path_w_cells experiments/path_w_cells.c
   /tmp/path_w_cells [depth] [maxlevel] [base] [dump]
   depth = length of the words in the units eta_2..eta_6 and their inverses (default 2);
   base = the root cells have side 1/base (default 1), and are halved up to maxlevel times. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N 6
#define P 13
#define MAXU 4096

typedef long long ll;

static int fold(int k) { k %= P; if (k < 0) k += P; return k < P - k ? k : P - k; }

static void mul(const ll *x, const ll *y, ll *r) {
  ll a[N + 1];
  memset(a, 0, sizeof a);
  for (int i = 1; i <= N; i++)
    for (int j = 1; j <= N; j++) {
      ll c = x[i - 1] * y[j - 1];
      if (c) { a[fold(i + j)] += c; a[fold(i - j)] += c; }
    }
  for (int k = 1; k <= N; k++) r[k - 1] = a[k] - 2 * a[0];
}

static void shiftc(const ll *x, ll *r) {
  memset(r, 0, N * sizeof(ll));
  for (int k = 1; k <= N; k++) r[fold(2 * k) - 1] += x[k - 1];
}

static ll T(const ll *d) {
  ll s = 0, q = 0;
  for (int i = 0; i < N; i++) { s += d[i]; q += d[i] * d[i]; }
  return P * q - 2 * s * s;
}

static ll U[MAXU][N];       /* units as numbers */
static ll M[MAXU][N][N];    /* and as matrices */
static int nu = 0;

static int find(const ll *w) {
  for (int i = 0; i < nu; i++) {
    int same = 1, neg = 1;
    for (int k = 0; k < N; k++) { if (U[i][k] != w[k]) same = 0; if (U[i][k] != -w[k]) neg = 0; }
    if (same || neg) return i;
  }
  return -1;
}

static void addunit(const ll *w) {
  if (find(w) >= 0 || nu >= MAXU) return;
  memcpy(U[nu], w, N * sizeof(ll));
  for (int j = 0; j < N; j++) {
    ll e[N] = {0}, c[N];
    e[j] = 1;
    mul(w, e, c);
    for (int i = 0; i < N; i++) M[nu][i][j] = c[i];
  }
  nu++;
}

static ll leaves[32], usedunit[MAXU];
static int maxlevel = 6, dump = 0, base = 1;
static ll failures = 0;

/* nearest lattice point (in T) to v/den: returns q; candidates: rounding, then raising the k
   smallest or lowering the k largest remainders by one */
static void nearest(const ll *v, ll den, ll *q) {
  ll r[N], d[N], best, bq[N], cur[N];
  int ord[N];
  for (int i = 0; i < N; i++) {
    ll a = v[i] >= 0 ? (2 * v[i] + den) / (2 * den) : -((-2 * v[i] + den) / (2 * den));
    r[i] = a; d[i] = v[i] - a * den; ord[i] = i;
  }
  for (int i = 0; i < N; i++)
    for (int j = i + 1; j < N; j++)
      if (d[ord[j]] < d[ord[i]]) { int t = ord[i]; ord[i] = ord[j]; ord[j] = t; }
  best = T(d); memcpy(bq, r, sizeof bq);
  for (int sign = -1; sign <= 1; sign += 2) {
    ll e[N]; memcpy(e, d, sizeof e); memcpy(cur, r, sizeof cur);
    for (int k = 0; k < N; k++) {
      int i = sign > 0 ? ord[k] : ord[N - 1 - k];
      /* raise the remainder (sign > 0): d += den, q -= 1 */
      e[i] += sign * den; cur[i] -= sign;
      ll t = T(e);
      if (t < best) { best = t; memcpy(bq, cur, sizeof bq); }
    }
  }
  memcpy(q, bq, N * sizeof(ll));
}

static void cell(int L, const ll *j) {
  ll den = (ll)base << L;
  for (int u = 0; u < nu; u++) {
    ll c2[N], v[N], q[N];
    for (int i = 0; i < N; i++) c2[i] = 2 * j[i] + 1;              /* centre, scaled by 2*den */
    for (int i = 0; i < N; i++) { v[i] = 0; for (int k = 0; k < N; k++) v[i] += M[u][i][k] * c2[k]; }
    nearest(v, 2 * den, q);
    ll worst = 0;
    for (int e = 0; e < 64 && worst < 6 * den * den; e++) {
      ll c[N], w[N];
      for (int i = 0; i < N; i++) c[i] = j[i] + ((e >> i) & 1);
      for (int i = 0; i < N; i++) {
        w[i] = -q[i] * den;
        for (int k = 0; k < N; k++) w[i] += M[u][i][k] * c[k];
      }
      ll t = T(w);
      if (t > worst) worst = t;
    }
    if (worst < 6 * den * den) {
      leaves[L]++; usedunit[u]++;
      if (dump) {
        printf("%d", L);
        for (int i = 0; i < N; i++) printf(" %lld", j[i]);
        printf(" %d", u);
        for (int i = 0; i < N; i++) printf(" %lld", q[i]);
        printf("\n");
      }
      return;
    }
  }
  if (L >= maxlevel) { failures++; return; }
  for (int e = 0; e < 64; e++) {
    ll jj[N];
    for (int i = 0; i < N; i++) jj[i] = 2 * j[i] + ((e >> i) & 1);
    cell(L + 1, jj);
  }
}

int main(int argc, char **argv) {
  int depth = argc > 1 ? atoi(argv[1]) : 2;
  if (argc > 2) maxlevel = atoi(argv[2]);
  if (argc > 3) base = atoi(argv[3]);
  if (argc > 4) dump = 1;
  ll one[N], eta[10][N];
  for (int i = 0; i < N; i++) one[i] = -1;
  /* eta_2 = t1, eta_3 = 1 + t2, eta_4 = t1 + t3, eta_5 = 1 + t2 + t4, eta_6 = t1 + t3 + t5 */
  ll e2[N] = {1, 0, 0, 0, 0, 0}, e3[N] = {-1, 0, -1, -1, -1, -1}, e4[N] = {1, 0, 1, 0, 0, 0},
     e5[N] = {-1, 0, -1, 0, -1, -1}, e6[N] = {1, 0, 1, 0, 1, 0};
  memcpy(eta[0], e2, sizeof e2); memcpy(eta[1], e3, sizeof e3); memcpy(eta[2], e4, sizeof e4);
  memcpy(eta[3], e5, sizeof e5); memcpy(eta[4], e6, sizeof e6);
  for (int g = 0; g < 5; g++) {           /* inverses: product of the other five conjugates */
    ll c[N], inv[N], t[N];
    memcpy(c, eta[g], sizeof c); memcpy(inv, one, sizeof inv);
    for (int s = 0; s < 5; s++) { shiftc(c, t); memcpy(c, t, sizeof c); mul(inv, c, t); memcpy(inv, t, sizeof inv); }
    mul(inv, eta[g], t);
    if (t[0] != -1) for (int i = 0; i < N; i++) inv[i] = -inv[i];
    memcpy(eta[5 + g], inv, sizeof inv);
  }
  addunit(one);
  int from = 0;
  for (int d = 0; d < depth; d++) {
    int to = nu;
    for (int u = from; u < to; u++)
      for (int g = 0; g < 10; g++) { ll w[N]; mul(U[u], eta[g], w); addunit(w); }
    from = to;
  }
  /* the root cells: a grid of side 1/base */
  ll total_root = 1;
  for (int i = 0; i < N; i++) total_root *= base;
  for (ll c = 0; c < total_root; c++) {
    ll j0[N], r = c;
    for (int i = 0; i < N; i++) { j0[i] = r % base; r /= base; }
    cell(0, j0);
  }
  if (!dump) {
    ll total = 0;
    printf("%d units up to sign\n", nu);
    for (int L = 0; L <= maxlevel; L++) if (leaves[L]) { printf("level %d: %lld leaves\n", L, leaves[L]); total += leaves[L]; }
    printf("total %lld leaves, %lld cells not settled at level %d\n", total, failures, maxlevel);
    int used = 0;
    for (int u = 0; u < nu; u++) if (usedunit[u]) used++;
    printf("%d different units used\n", used);
  }
  return 0;
}
