\\ Path I: the two-dimensional block at exponent 13.
\\
\\ From x^13 + y^13 + z^13 = 0 put a = -x^13/z^13 and w = x y^3 z^9 / z^13. Then
\\     C :  w^13 = a (1 - a)^3          (genus 6)
\\ Cycling x -> y -> z -> x induces the order-3 map
\\     sigma(a, w) = (1 - 1/a,  -w^9 / (a (1-a)^2))
\\ and H = C / sigma has genus 2. Rational solutions of Fermat's equation map to rational
\\ points of H.
\\
\\ Points of H over F_q are counted by  #H(F_q) = (N0 + N1 + N2)/3,
\\ N_i = #{P on C over F_{q^3} : Frob_q(P) = sigma^i(P)}.
\\ From #H(F_q), #H(F_{q^2}) we get the characteristic polynomial of Frobenius on the block.
\\ Its reduction mod 2 describes how Frobenius moves the "half-points" of the block:
\\ an irreducible quartic mod 2 means NO half-point and no half-step is fixed.

sig(P) = [1 - 1/P[1], -P[2]^9 / (P[1] * (1 - P[1])^2)];

countH(l, k) = {
  my(q = l^k, g = ffgen([l, 3*k], 't), z = ffprimroot(g), n = l^(3*k) - 1, e, a, w, P, F, S, N = [3, 0, 0]);
  if (n % 13 == 0, error("13 divides the group order; unique-root shortcut invalid"));
  e = lift(Mod(13, n)^-1);
  for (i = 1, n - 1,              \\ a = z^i, skipping a = 1 (i = 0)
    a = z^i;
    w = (a * (1 - a)^3)^e;
    P = [a, w]; F = [a^q, w^q];
    if (F == P, N[1]++);
    S = sig(P);
    if (F == S, N[2]++);
    S = sig(S);
    if (F == S, N[3]++);
  );
  if ((N[1] + N[2] + N[3]) % 3, error("count not divisible by 3"));
  (N[1] + N[2] + N[3]) / 3;
}

frobpoly(l) = {
  my(n1 = countH(l, 1), n2 = countH(l, 2), s1 = l + 1 - n1, s2 = l^2 + 1 - n2, e1 = s1, e2 = (s1^2 - s2)/2, P);
  P = 'T^4 - e1*'T^3 + e2*'T^2 - l*e1*'T + l^2;
  print("l=", l, ": #H(F_l)=", n1, " #H(F_l^2)=", n2, "   Frobenius polynomial ", P);
  print("      mod 2: ", lift(factormod(P, 2)), "    #block(F_l) = ", subst(P, 'T, 1));
  P;
}

\\ candidate model recalled from tables of genus-2 curves with this kind of symmetry
cand = x^6 - 8*x^4 - 8*x^3 + 8*x^2 + 12*x - 8;
{
forprime(l = 5, 11,
  my(P = frobpoly(l), Q = hyperellcharpoly(Mod(1, l) * cand));
  print("      candidate curve: ", Q, "   same: ", Q == subst(P, 'T, 'x), "   same up to sign twist: ", subst(Q, 'x, -'x) == subst(P, 'T, 'x));
);
}
