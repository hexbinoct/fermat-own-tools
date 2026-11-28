\\ Path I, continued: point counts of H = C/sigma at primes l = 1, 3, 9 mod 13 (where the block
\\ is not degenerate), compared with a candidate hyperelliptic model.
sig(P) = [1 - 1/P[1], -P[2]^9 / (P[1] * (1 - P[1])^2)];

countH1(l) = {
  my(g = ffgen([l, 3], 't), z = ffprimroot(g), n = l^3 - 1, m, e, mu, a, c, w, P, F, S, N = [3, 0, 0]);
  if (n % 13 || (n \ 13) % 13 == 0, error("expected 13 exactly dividing l^3 - 1"));
  m = n \ 13; e = lift(Mod(13, m)^-1); mu = z^m;
  for (i = 1, n - 1,
    a = z^i; c = a * (1 - a)^3;
    if (c^m != 1, next);
    w = c^e;
    for (j = 1, 13,
      P = [a, w]; F = [a^l, w^l];
      if (F == P, N[1]++);
      S = sig(P); if (F == S, N[2]++);
      S = sig(S); if (F == S, N[3]++);
      w *= mu;
    );
  );
  if ((N[1] + N[2] + N[3]) % 3, error("count not divisible by 3"));
  (N[1] + N[2] + N[3]) / 3;
}

cand = x^6 - 8*x^4 - 8*x^3 + 8*x^2 + 12*x - 8;
{
foreach([29, 53, 61, 79, 107], l,
  my(n1 = countH1(l), Q = hyperellcharpoly(Mod(1, l) * cand));
  print("l=", l, " (", l % 13, " mod 13): #H(F_l) = ", n1, ", trace = ", l + 1 - n1,
        "   candidate: ", Q, "  trace = ", -polcoeff(Q, 3), "   (l mod 4 = ", l % 4, ")");
);
}
