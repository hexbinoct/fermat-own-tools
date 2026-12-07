\\ Path S: unique factorisation for the numbers built from a p-th root of unity, p = 13, 17, 19.
\\
\\ Data for tools/gen_pid.py, which writes Fermat/<Name>/Primes.lean. Nothing here is trusted
\\ by the proofs: Lean re-checks every polynomial identity.
\\
\\ For the exponent p (set below from the command line) and Minkowski's bound M:
\\   - list the primes q <= M whose prime factors have norm q^f <= M  (f = order of q mod p);
\\   - for each, one prime factor P = (q, g(zeta)) with g a monic factor of Phi_p modulo q,
\\     a generator alpha = A(zeta) of P, and the cofactors
\\        Phi = g*h + q*k,   A*B = q + Q1*Phi,   A*G = g + Q2*Phi,   A = q*s + g*t.
\\ One line per prime:  q | f | g | h | k | A | B | G | Q1 | Q2 | s | t   (coefficient lists,
\\ constant term first).
\\
\\ Run:  echo "p = 13" | cat - experiments/path_s_principal.gp | gp -q

default(parisize, 512000000);
Phi = polcyclo(p, 'x);
n = p - 1;
M = floor((4/Pi)^(n/2) * n!/n^n * sqrt(p^(p-2)));
print("# p = ", p, "  Minkowski bound = ", (4/Pi)^(n/2) * n!/n^n * sqrt(p^(p-2)), "  M = ", M);
K = bnfinit(Phi, 1);
print("# class number ", K.no);

cen(a, q) = centerlift(Mod(a, q));
cenpol(f, q) = { my(v = Vecrev(f)); Polrev(vector(#v, i, cen(v[i], q)), 'x); }
out(f) = { my(v = Vecrev(f)); if (#v == 0, v = [0]); v; }

\\ try to find a generator with small coefficients: multiply by units and keep the smallest
size2(f) = { my(v = Vecrev(f)); sum(i = 1, #v, v[i]^2); }

{
forprime (q = 2, M,
  if (q == p, next);
  f = znorder(Mod(q, p));
  if (q^f > M, next);
  dec = idealprimedec(K, q);
  P = dec[1];
  g0 = gcd(Mod(1, q) * lift(nfbasistoalg(K, P[2])), Mod(1, q) * Phi);
  g0 = g0 / pollead(g0);
  if (poldegree(g0) != f, error("degree of g"));
  g = lift(g0);
  \\ in degree one write g as x - c with 0 < c < q
  if (f == 1, g = 'x - (q - polcoeff(g, 0)));
  v = bnfisprincipal(K, P);
  if (v[1] != 0 && #v[1] > 0 && v[1] != vector(#v[1])~, error("not principal"));
  A = lift(nfbasistoalg(K, v[2]));
  \\ the generator vanishes modulo (q, g)
  dr = divrem(A, g);
  t = cenpol(dr[1], q);
  s = (A - g*t) / q;
  if (denominator(content(s)) != 1, error("A not in (q, g)"));
  h = cenpol(lift(Mod(1, q) * Phi / g0), q);
  k = (Phi - g*h) / q;
  if (denominator(content(k)) != 1, error("g does not divide Phi mod q"));
  B = lift(Mod(q, Phi) / Mod(A, Phi));
  G = lift(Mod(g, Phi) / Mod(A, Phi));
  if (denominator(content(B)) != 1 || denominator(content(G)) != 1, error("cofactors"));
  Q1 = (A*B - q) / Phi;
  Q2 = (A*G - g) / Phi;
  print(q, " | ", f, " | ", out(g), " | ", out(h), " | ", out(k), " | ", out(A), " | ", out(B),
        " | ", out(G), " | ", out(Q1), " | ", out(Q2), " | ", out(s), " | ", out(t)));
}
