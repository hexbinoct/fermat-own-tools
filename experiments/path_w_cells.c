/* Path W: a certificate for division with remainder in the six-component numbers at 13.

   The numbers are whole-number combinations of t_k = z^k + z^-k, z a 13th root of unity. The
   basis is ordered e0..e5 = t1, t2, t4, t5, t3, t6, so that the conjugation z -> z^2 is the
   cyclic shift of the components (as in Fermat/Thirteen/Six/Basic.lean).
   T(d) = 13*sum(d_k^2) - 2*(sum d_k)^2 is the sum of the squares of the six real values;
   T < 6 gives |norm| < 1. Multiplying by a unit does not change the norm. So a point t of the
   unit cube is settled by a unit u and a lattice point q with T(u*t - q) < 6.

   The cube is cut into cells of side 1/base, each halved once where needed (maxlevel 1).
   A cell with centre c and side 1/den is a leaf if for one unit u and one lattice point q

       mode 1 (bound):    T(W) + 2*sum_k |B(W, u*e_k)| + K_u < 24*den^2,
                          W = 2*den*(u*c - q),  B the bilinear form of T,
                          K_u = max over signs of T(u*(+-1, .., +-1));
       mode 0 (corners):  T(u*x - q) < 6 at the 64 corners x.

   Either implies T(u*x - q) < 6 on the whole cell (T is convex). q is the lattice point
   nearest to u*c in T, which is the componentwise rounding changed by a vector delta in
   {-1,0,1}^6.

   Without "dump": statistics. With "dump": the certificate that tools/gen_six_division.py
   turns into Lean:
       U <number of units used>
       <u (6)> <1/u (6)> <K_u>                       one line per unit, renumbered
       C <code>                                      one line per root cell, j0 slowest;
       S <code> x 64                                 or its 64 halves (bit i of the position
                                                     is the half in coordinate i)
   code = unit + 128*sum_i (delta_i + 1)*3^i.

   cc -O2 -o /tmp/path_w_cells experiments/path_w_cells.c
   /tmp/path_w_cells [depth] [maxlevel] [base] [mode] [dump] [canonical]
   depth = length of the words in the units eta_2..eta_6 and their inverses (default 3).
   With a sixth argument only the cells with j0 = max(j) and sum(j) <= 3*base are settled
   (the conjugation and x -> -x carry every cell to one of these); see the code for the format.

   Earlier measurements with this program (basis in natural order, cells halved repeatedly,
   mode 0): with the identity alone 4.1 million cells of side 1/16 are not settled; with the
   61 words of length <= 2: 412,462 leaves, all settled; with 231 words: 252,694. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N 6
#define P 13
#define MAXU 4096

typedef long long ll;

static const int EXP[N] = {1, 2, 4, 5, 3, 6};
static const int IDX[7] = {-1, 0, 1, 4, 2, 3, 5};

static int fold(int k) { k %= P; if (k < 0) k += P; return k < P - k ? k : P - k; }

static void mul(const ll *x, const ll *y, ll *r) {
  ll a[N + 1];
  memset(a, 0, sizeof a);
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++) {
      ll c = x[i] * y[j];
      if (c) { a[fold(EXP[i] + EXP[j])] += c; a[fold(EXP[i] - EXP[j])] += c; }
    }
  for (int i = 0; i < N; i++) r[i] = a[EXP[i]] - 2 * a[0];
}

static void shiftc(const ll *x, ll *r) { for (int i = 0; i < N; i++) r[(i + 1) % N] = x[i]; }

static ll T(const ll *d) {
  ll s = 0, q = 0;
  for (int i = 0; i < N; i++) { s += d[i]; q += d[i] * d[i]; }
  return P * q - 2 * s * s;
}

static ll Bil(const ll *x, const ll *y) {
  ll sx = 0, sy = 0, p = 0;
  for (int i = 0; i < N; i++) { sx += x[i]; sy += y[i]; p += x[i] * y[i]; }
  return P * p - 2 * sx * sy;
}

static ll U[MAXU][N], Uinv[MAXU][N];
static ll M[MAXU][N][N];
static ll Ku[MAXU];
static int nu = 0;

static void inverse(const ll *g, ll *inv) {
  ll c[N], t[N];
  for (int i = 0; i < N; i++) inv[i] = -1;
  memcpy(c, g, N * sizeof(ll));
  for (int s = 0; s < 5; s++) {
    shiftc(c, t); memcpy(c, t, sizeof c);
    mul(inv, c, t); memcpy(inv, t, N * sizeof(ll));
  }
  mul(inv, g, t);
  if (t[0] != -1) for (int i = 0; i < N; i++) inv[i] = -inv[i];
  mul(inv, g, t);
  for (int i = 0; i < N; i++) if (t[i] != -1) { fprintf(stderr, "not a unit\n"); exit(1); }
}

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
  inverse(w, Uinv[nu]);
  for (int j = 0; j < N; j++) {
    ll e[N] = {0}, c[N];
    e[j] = 1;
    mul(w, e, c);
    for (int i = 0; i < N; i++) M[nu][i][j] = c[i];
  }
  Ku[nu] = 0;
  for (int e = 0; e < 64; e++) {
    ll v[N];
    for (int i = 0; i < N; i++) {
      v[i] = 0;
      for (int k = 0; k < N; k++) v[i] += ((e >> k) & 1 ? 1 : -1) * M[nu][i][k];
    }
    ll t = T(v);
    if (t > Ku[nu]) Ku[nu] = t;
  }
  nu++;
}

static ll leaves[2], usedunit[MAXU];
static int maxlevel = 1, dump = 0, base = 8, mode = 1;
static ll failures = 0;

/* v = den2*(u*centre); q = nearest lattice point in T; returns the code of delta */
static int nearest(const ll *v, ll den2, ll *q) {
  ll r[N], d[N], best, bq[N], cur[N];
  int ord[N];
  for (int i = 0; i < N; i++) {
    ll a = v[i] + den2 / 2, b = a / den2;
    if (a % den2 != 0 && a < 0) b--;                       /* floor((v + den2/2)/den2) */
    r[i] = b; d[i] = v[i] - b * den2; ord[i] = i;
  }
  for (int i = 0; i < N; i++)
    for (int j = i + 1; j < N; j++)
      if (d[ord[j]] < d[ord[i]]) { int t = ord[i]; ord[i] = ord[j]; ord[j] = t; }
  best = T(d); memcpy(bq, r, sizeof bq);
  for (int sign = -1; sign <= 1; sign += 2) {
    ll e[N]; memcpy(e, d, sizeof e); memcpy(cur, r, sizeof cur);
    for (int k = 0; k < N; k++) {
      int i = sign > 0 ? ord[k] : ord[N - 1 - k];
      e[i] += sign * den2; cur[i] -= sign;
      ll t = T(e);
      if (t < best) { best = t; memcpy(bq, cur, sizeof bq); }
    }
  }
  int code = 0, pw = 1;
  for (int i = 0; i < N; i++) { code += (int)(bq[i] - r[i] + 1) * pw; pw *= 3; q[i] = bq[i]; }
  return code;
}

/* returns the code of the leaf, or -1 */
static int try_cell(ll den, const ll *j) {
  for (int u = 0; u < nu; u++) {
    ll c2[N], v[N], q[N];
    for (int i = 0; i < N; i++) c2[i] = 2 * j[i] + 1;
    for (int i = 0; i < N; i++) { v[i] = 0; for (int k = 0; k < N; k++) v[i] += M[u][i][k] * c2[k]; }
    int dc = nearest(v, 2 * den, q);
    int ok;
    if (mode == 1) {
      ll W[N], col[N], bnd;
      for (int i = 0; i < N; i++) W[i] = v[i] - 2 * den * q[i];
      bnd = T(W) + Ku[u];
      for (int k = 0; k < N; k++) {
        for (int i = 0; i < N; i++) col[i] = M[u][i][k];
        ll bb = Bil(W, col);
        bnd += 2 * (bb < 0 ? -bb : bb);
      }
      ok = bnd < 24 * den * den;
    } else {
      ll worst = 0;
      for (int e = 0; e < 64 && worst < 6 * den * den; e++) {
        ll w[N];
        for (int i = 0; i < N; i++) {
          w[i] = -q[i] * den;
          for (int k = 0; k < N; k++) w[i] += M[u][i][k] * (j[k] + ((e >> k) & 1));
        }
        ll t = T(w);
        if (t > worst) worst = t;
      }
      ok = worst < 6 * den * den;
    }
    if (ok) { usedunit[u]++; return u + MAXU * dc; }
  }
  return -1;
}

static int remap[MAXU];

int main(int argc, char **argv) {
  int depth = argc > 1 ? atoi(argv[1]) : 3;
  if (argc > 2) maxlevel = atoi(argv[2]);
  if (argc > 3) base = atoi(argv[3]);
  if (argc > 4) mode = atoi(argv[4]);
  if (argc > 5) dump = 1;
  ll one[N], eta[10][N];
  for (int i = 0; i < N; i++) one[i] = -1;
  /* eta_2 = t1, eta_3 = 1 + t2, eta_4 = t1 + t3, eta_5 = 1 + t2 + t4, eta_6 = t1 + t3 + t5 */
  for (int g = 0; g < 5; g++) for (int i = 0; i < N; i++) eta[g][i] = (g % 2) ? -1 : 0;
  eta[0][IDX[1]] += 1;
  eta[1][IDX[2]] += 1;
  eta[2][IDX[1]] += 1; eta[2][IDX[3]] += 1;
  eta[3][IDX[2]] += 1; eta[3][IDX[4]] += 1;
  eta[4][IDX[1]] += 1; eta[4][IDX[3]] += 1; eta[4][IDX[5]] += 1;
  for (int g = 0; g < 5; g++) inverse(eta[g], eta[5 + g]);
  addunit(one);
  int from = 0;
  for (int d = 0; d < depth; d++) {
    int to = nu;
    for (int u = from; u < to; u++)
      for (int g = 0; g < 10; g++) { ll w[N]; mul(U[u], eta[g], w); addunit(w); }
    from = to;
  }
  if (argc > 6) {
    /* canonical cells only: the conjugation (cyclic shift) and x -> -x act on the cells, so it
       is enough to settle the cells with j0 = max(j) and sum(j) <= 3*base. Output: one line per
       cell with j1..j5 <= j0, j0 slowest:  C code | S 64 codes | X (sum too large, not needed) */
    ll ncell = 0, nx = 0, nsp = 0;
    int cap = 0, cnt = 0, *buf = NULL; char *kind = NULL;
    for (int pass = 0; pass < 2; pass++) {
      int pos = 0;
      if (pass == 1) {
        int used = 0;
        for (int u = 0; u < nu; u++) if (usedunit[u]) remap[u] = used++;
        if (used > 128) { fprintf(stderr, "more than 128 units\n"); return 1; }
        printf("U %d\n", used);
        for (int u = 0; u < nu; u++) if (usedunit[u]) {
          for (int i = 0; i < N; i++) printf("%lld ", U[u][i]);
          for (int i = 0; i < N; i++) printf("%lld ", Uinv[u][i]);
          printf("%lld\n", Ku[u]);
        }
      }
      for (ll j0 = 0; j0 < base; j0++) {
        ll side = j0 + 1, tot = side * side * side * side * side;
        for (ll c = 0; c < tot; c++) {
          ll j[N], r = c, sum = j0;
          j[0] = j0;
          for (int i = N - 1; i >= 1; i--) { j[i] = r % side; r /= side; sum += j[i]; }
          if (pass == 0) {
            if (cnt + 65 > cap) { cap = cap ? 2 * cap : 1 << 20; buf = realloc(buf, cap * sizeof(int)); kind = realloc(kind, cap); }
            if (sum > 3 * base) { kind[cnt] = 'X'; buf[cnt++] = 0; nx++; continue; }
            int code = try_cell(base, j);
            if (code >= 0) { kind[cnt] = 'C'; buf[cnt++] = code; ncell++; continue; }
            kind[cnt] = 'S'; buf[cnt++] = 0; nsp++;
            for (int e = 0; e < 64; e++) {
              ll jj[N];
              for (int i = 0; i < N; i++) jj[i] = 2 * j[i] + ((e >> i) & 1);
              int cc = try_cell(2 * base, jj);
              if (cc < 0) { fprintf(stderr, "not settled\n"); return 1; }
              kind[cnt] = 's'; buf[cnt++] = cc;
            }
          } else {
            if (kind[pos] == 'X') { printf("X\n"); pos++; }
            else if (kind[pos] == 'C') { printf("C %d\n", remap[buf[pos] % MAXU] + 128 * (buf[pos] / MAXU)); pos++; }
            else {
              pos++; printf("S");
              for (int e = 0; e < 64; e++, pos++) printf(" %d", remap[buf[pos] % MAXU] + 128 * (buf[pos] / MAXU));
              printf("\n");
            }
          }
        }
      }
    }
    fprintf(stderr, "canonical cells: %lld leaves, %lld halved, %lld not needed\n", ncell, nsp, nx);
    return 0;
  }
  ll total_root = 1;
  for (int i = 0; i < N; i++) total_root *= base;
  int *codes = malloc(sizeof(int) * total_root);
  int (*sub)[64] = NULL;
  ll nsplit = 0, capsplit = 0;
  ll *splitidx = malloc(sizeof(ll) * total_root);
  for (ll c = 0; c < total_root; c++) {
    ll j0[N], r = c;
    for (int i = N - 1; i >= 0; i--) { j0[i] = r % base; r /= base; }      /* j0 slowest */
    int code = try_cell(base, j0);
    codes[c] = code; splitidx[c] = -1;
    if (code >= 0) { leaves[0]++; continue; }
    if (maxlevel < 1) { failures++; continue; }
    if (nsplit == capsplit) {
      capsplit = capsplit ? 2 * capsplit : 1024;
      sub = realloc(sub, capsplit * sizeof *sub);
    }
    splitidx[c] = nsplit;
    for (int e = 0; e < 64; e++) {
      ll jj[N];
      for (int i = 0; i < N; i++) jj[i] = 2 * j0[i] + ((e >> i) & 1);
      int cc = try_cell(2 * base, jj);
      sub[nsplit][e] = cc;
      if (cc < 0) failures++; else leaves[1]++;
    }
    nsplit++;
  }
  if (!dump) {
    printf("%d units up to sign\n", nu);
    printf("level 0: %lld leaves\nlevel 1: %lld leaves (%lld cells halved)\n",
           leaves[0], leaves[1], nsplit);
    printf("%lld cells not settled\n", failures);
    int used = 0;
    for (int u = 0; u < nu; u++) if (usedunit[u]) used++;
    printf("%d different units used\n", used);
    return 0;
  }
  if (failures) { fprintf(stderr, "not settled: %lld\n", failures); return 1; }
  int used = 0;
  for (int u = 0; u < nu; u++) if (usedunit[u]) remap[u] = used++;
  if (used > 128) { fprintf(stderr, "more than 128 units\n"); return 1; }
  printf("U %d\n", used);
  for (int u = 0; u < nu; u++) if (usedunit[u]) {
    for (int i = 0; i < N; i++) printf("%lld ", U[u][i]);
    for (int i = 0; i < N; i++) printf("%lld ", Uinv[u][i]);
    printf("%lld\n", Ku[u]);
  }
  for (ll c = 0; c < total_root; c++) {
    if (splitidx[c] < 0) {
      printf("C %d\n", remap[codes[c] % MAXU] + 128 * (codes[c] / MAXU));
      continue;
    }
    printf("S");
    for (int e = 0; e < 64; e++) {
      int cc = sub[splitidx[c]][e];
      printf(" %d", remap[cc % MAXU] + 128 * (cc / MAXU));
    }
    printf("\n");
  }
  return 0;
}
