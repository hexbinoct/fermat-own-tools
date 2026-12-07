\\ Q5, structure: for a fixed k (3 not dividing k), which prime exponents p can have
\\ q = 2kp + 1 prime and still NOT be settled by q?
\\
\\ Write n = 2k. For a prime q = 1 (mod n):
\\   (a) fails  <=>  x^n - 1 and (x+1)^n - 1 have a common root mod q
\\              <=>  q divides Wendt's resultant W_n = Res(x^n - 1, (x+1)^n - 1)
\\   (b) fails  <=>  q divides n^n - 1
\\ So the exceptional exponents for k are the primes p with q = np + 1 a prime factor of
\\ W_n * (n^n - 1): a finite list.  For every other prime p:  2kp + 1 prime  =>  Case I for p.
\\
\\ W_n is not factored as one huge number.  Since n is even,
\\   W_n = prod over i, j mod n of (1 + z^i + z^j),          z a primitive n-th root of 1,
\\ and grouping the pairs (i, j) by the action (i, j) -> (t i, t j) of the units t mod m,
\\ m = n / gcd(i, j, n), gives
\\   W_n = +- prod over m | n, over orbits of pairs with gcd(i, j, m) = 1,
\\                 of Norm_{Q(z_m)/Q} (1 + z_m^i + z_m^j).
\\ Each norm is at most 3^phi(m) in absolute value, so every factor is small and is
\\ factored completely.  The product is compared with the resultant computed directly.
\\
\\ n^n - 1 = prod over d | n of Phi_d(n).  These can be large (91 digits at k = 47); each is
\\ given TLIM seconds and anything left unfactored is reported, never silently dropped.
\\
\\ Everything printed is COMPUTED.  Run:  gp -q experiments/path_l_wendt.gp < /dev/null

default(parisizemax, 1000000000);    \\ the quadratic sieve inside factor() needs room
default(factor_proven, 1);           \\ large factors proved prime, not only pseudoprime

KMIN = 1;
KMAX = 50;
TLIM = 900;          \\ seconds allowed per cyclotomic value Phi_d(n) of n^n - 1
                     \\ (the slowest, Phi_47(94), took about 2 minutes; whole run about 6)

orbnorms(m) =
{
  my(seen = matrix(m, m), L = List(), U = select(t -> gcd(t, m) == 1, [1..m]), P = polcyclo(m));
  for (i = 0, m - 1, for (j = 0, m - 1,
    if (gcd(gcd(i, j), m) == 1 && !seen[i + 1, j + 1],
      foreach (U, t, seen[(t * i) % m + 1, (t * j) % m + 1] = 1);
      listput(L, norm(Mod(1 + x^i + x^j, P))))));
  Vec(L);
}

\\ primes q in the set Q with q = n p + 1, p an odd prime; returns the list of [p, q]
exceptional(Q, n) =
{
  my(L = List());
  foreach (Q, q,
    if ((q - 1) % n == 0 && (q - 1) / n > 2 && isprime((q - 1) / n), listput(L, [(q - 1) / n, q])));
  vecsort(Vec(L));
}

\\ complete factorisation of N within TLIM seconds, else [primes found, unfactored cofactor]
tryfactor(N) =
{
  my(F, Q, C = 1, G);
  if (N == 1, return([[], 1]));
  F = factor(N, 2^22);                      \\ trial division only; last entry may be composite
  Q = List();
  for (i = 1, matsize(F)[1],
    if (isprime(F[i, 1]), listput(Q, F[i, 1]), C *= F[i, 1]^F[i, 2]));
  if (C > 1,
    G = alarm(TLIM, factor(C));
    if (type(G) == "t_ERROR",
      return([Vec(Q), C]),
      for (i = 1, matsize(G)[1], listput(Q, G[i, 1])); C = 1));
  [Vec(Q), C];
}

{
  my(allA = List(), allB = List(), incomplete = List());
  for (k = KMIN, KMAX,
    if (k % 3 == 0, next);
    my(n = 2 * k, t0 = getabstime(), Wd, prodN = 1, QA = Set(), QB = Set(), nn = 0, big = 0,
       EA, EB, left = List(), r);
    \\ --- (a): Wendt's resultant through the orbit norms
    fordiv (n, m,
      foreach (orbnorms(m), N,
        nn++; prodN *= N; big = max(big, #digits(abs(N)));
        if (abs(N) > 1, QA = setunion(QA, Set(factor(abs(N))[, 1]~)))));
    Wd = polresultant(x^n - 1, (x + 1)^n - 1);
    if (abs(Wd) != abs(prodN), error("orbit product differs from the resultant at k = ", k));
    EA = exceptional(QA, n);
    \\ --- (b): n^n - 1
    fordiv (n, d,
      r = tryfactor(polcyclo(d, n));
      QB = setunion(QB, Set(r[1]));
      if (r[2] > 1, listput(left, [d, #digits(r[2])])));
    EB = exceptional(QB, n);
    print("k=", k, "  W: ", #digits(abs(Wd)), " digits = ", nn, " norms (largest ", big,
          " digits), ", #QA, " primes;  (a) exceptional p: ", vector(#EA, i, EA[i][1]),
          "  (b) exceptional p: ", vector(#EB, i, EB[i][1]),
          if (#left, Str("  (b) UNFACTORED [d, digits]: ", Vec(left)), ""),
          "   [", (getabstime() - t0) \ 1000, " s]");
    foreach (EA, e, listput(allA, [k, e[1], e[2]]));
    foreach (EB, e, listput(allB, [k, e[1], e[2]]));
    if (#left, listput(incomplete, [k, Vec(left)])));
  print();
  print("all exceptional [k, p, q] from (a): ", Vec(allA));
  print("all exceptional [k, p, q] from (b): ", Vec(allB));
  print("k with n^n - 1 not completely factored within ", TLIM, " s: ", Vec(incomplete));
}
