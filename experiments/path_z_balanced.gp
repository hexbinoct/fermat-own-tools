\\ Path Z: a balanced generator for each small prime of the real numbers at p.
\\
\\ For the real numbers at p (n = (p-1)/2 components, basis t_(g^i), trace form
\\ T(x) = p*sum x_i^2 - 2*(sum x_i)^2) and a prime q != p, a prime ideal above q is
\\ {x : x(t) = 0 in F_q[X]/(h)} for an irreducible factor h (of degree f) of the minimal
\\ polynomial of t = t_1 modulo q: a lattice of index q^f. This script finds in it, by lattice
\\ reduction and enumeration of short vectors (a search, in floating point where it tests
\\ norms), the number of norm exactly +-q^f with the least T, and prints one line per prime:
\\
\\     q  f  T  x_1 ... x_n          (components in the order of the basis)
\\
\\ Why the least T: |norm(x)| <= (T(x)/n)^(n/2), so a small T bounds the norm, and the norm
\\ can then be certified from its residues modulo two auxiliary primes, without multiplying
\\ n-component numbers (tools/gen_fourteen_primes.py; journal entry 43).
\\
\\ The primes treated: every q = +-1 (mod p) up to PZ_QMAX (f = 1), and every other prime
\\ q != p whose least power q^f = +-1 (mod p), f >= 2, is at most PZ_QMAX.
\\
\\ Run:  PZ_P=29 PZ_QMAX=14703028 gp -q experiments/path_z_balanced.gp < /dev/null
\\ (PZ_STATS=1 prints only a summary; PZ_STEP=k takes every k-th of the primes with f = 1.)
\\ PZ_QMIN=m starts at m instead of 2 (to run a long search in several pieces; the primes
\\ with f > 1 are small, so they are in the first piece).

P = eval(getenv("PZ_P"));
QMAX = eval(getenv("PZ_QMAX"));
QMIN = if(getenv("PZ_QMIN"), eval(getenv("PZ_QMIN")), 2);
STEP = if(getenv("PZ_STEP"), eval(getenv("PZ_STEP")), 1);
STATS = if(getenv("PZ_STATS"), 1, 0);

n = (P - 1) / 2;
g = lift(znprimroot(P));
EXPv = vector(n, i, my(k = lift(Mod(g, P)^(i - 1))); min(k, P - k));
mp = minpoly(Mod(x + x^(P - 1), polcyclo(P)));
emb = matrix(n, n, j, i, 2 * cos(2 * Pi * EXPv[i] * lift(Mod(g, P)^(j - 1)) / P));
G = matrix(n, n, i, j, if(i == j, P - 2, -2));

\\ the least f >= 1 with q^f = +-1 (mod p)
degree(q) = { my(f = 1, k = q % P); while(k != 1 && k != P - 1, k = k * q % P; f++); f; }

doprime(q) = {
  my(f, h, tau, A, K, B, Gm, U, Gr, BU, bound, res, V, best, bestx, xx, nm, T, cmax, target);
  f = degree(q);
  target = q^f;
  if(f == n, return([f, n * q^2, vector(n, i, -q)]));   \\ q stays prime: the number q itself
  h = factormod(mp, q)[1, 1];
  if(poldegree(h) != f, error("degree of the factor at ", q));
  \\ tau[k] = image of t_k in F_q[X]/(h)
  tau = vector(n);
  tau[1] = Mod(x, h);
  if(n > 1, tau[2] = tau[1]^2 - 2);
  for(k = 3, n, tau[k] = tau[1] * tau[k - 1] - tau[k - 2]);
  A = matrix(f, n, a, i, polcoeff(lift(tau[EXPv[i]]), a - 1));
  K = lift(matker(A));                    \\ kernel over F_q
  B = mathnfmodid(K, q);                  \\ the lattice q*Z^n + kernel
  Gm = B~ * G * B;
  U = qflllgram(Gm);
  Gr = U~ * Gm * U;
  BU = B * U;
  best = 0; bestx = 0; cmax = 300;
  while(best == 0,
    bound = floor(n * (cmax * target)^(2 / n));
    res = qfminim(Gr, bound, , 0);
    V = res[3];
    for(c = 1, matsize(V)[2],
      xx = BU * V[, c];
      T = xx~ * G * xx;
      if(best != 0 && T >= best, next);
      nm = round(prod(j = 1, n, (emb * xx)[j]));
      if(abs(nm) == target, best = T; bestx = xx));
    cmax = cmax * 4);
  return([f, best, bestx~]);
}

{
  my(cnt = 0, tot = 0, worst = 0, worstq = 0, d, C, f);
  forprime(q = QMIN, QMAX,
    if(q == P, next);
    f = degree(q);
    if(f == 1,
      cnt++;
      if(cnt % STEP != 0, next),
      if(q^f > QMAX, next));
    d = doprime(q);
    tot++;
    C = ceil((d[2] / n)^(n / 2) / q^f);
    if(C > worst, worst = C; worstq = q);
    if(!STATS, print(q, " ", d[1], " ", d[2], " ", strjoin(apply(z -> Str(z), Vec(d[3])), " "))));
  if(STATS,
    print("p = ", P, ": primes = +-1 below ", QMAX, ": ", cnt, "; treated ", tot);
    print("  largest (T/n)^(n/2) / q^f: ", worst, " at q = ", worstq));
}
