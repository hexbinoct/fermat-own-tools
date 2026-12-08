\\ Path T: the real half of the numbers built from a p-th root of unity.
\\
\\ For each prime p: the real numbers are those built from theta = zeta + 1/zeta, with
\\ n = (p-1)/2 components. The real descent (Fermat/Kummer/RealDescent.lean) needs unique
\\ factorisation there only. This script tabulates what that costs:
\\   - the class number of the real system (computed by PARI; for these degrees unconditional
\\     after bnfcertify);
\\   - Minkowski's bound n!/n^n * sqrt(p^(n-1))  (no complex places);
\\   - the primes q below the bound with a prime factor of norm q^f below the bound, where
\\     f = order of q in (Z/p)^* / {+-1};
\\   - Hermite's bound C with C^2 = (4/3)^(n(n-1)/2) * p^(n-1) / n^n: the constant in the
\\     whole-number route (an ideal with a second generator of index above C contains a
\\     smaller element), and the primes with a factor of norm below C.
\\ Compare the full system: bounds 306, 13254, 105933, 9324406 for 13, 17, 19, 23.
\\
\\ Run:  gp -q experiments/path_t_real.gp < /dev/null

default(parisize, 1024000000);

forder(q, p) = { my(o = znorder(Mod(q, p))); if (o % 2 == 0, o / 2, o); }

small(p, B) = {
  my(L = List());
  forprime (q = 2, floor(B),
    if (q == p, next);
    if (q^forder(q, p) <= B, listput(L, [q, forder(q, p)])));
  Vec(L);
}

{
forprime (p = 5, 31,
  my(n = (p - 1) / 2, M, C, K, h);
  M = n! / n^n * sqrt(p^(n - 1));
  C = sqrt((4/3)^(n * (n - 1) / 2) * p^(n - 1) / n^n);
  K = bnfinit(polsubcyclo(p, n), 1);
  h = K.no;
  print("p = ", p, "  n = ", n, "  class number of the real system = ", h,
        "  certified = ", bnfcertify(K));
  print("   Minkowski bound ", precision(M, 9), "  primes to treat: ", #small(p, M),
        if (#small(p, M) <= 12, Str("  ", small(p, M)), ""));
  print("   Hermite bound   ", precision(C, 9), "  primes to treat: ", #small(p, C),
        if (#small(p, C) <= 12, Str("  ", small(p, C)), ""));
);
}
