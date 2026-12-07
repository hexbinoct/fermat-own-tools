\\ x^5 + y^5 = 2 z^5, the case 5 does not divide z.
\\ After the key lemma the second layer is NOT "5^4 b M(a,b) is a fifth power" but
\\ "M(a,b) is a square": 16 M(a,b) = c^4 + 10 c^2 d^2 + 5 d^4 with c = 2a+b, d = b.
\\ Question: is the curve  W^2 = c^4 + 10 c^2 d^2 + 5 d^4  finite (rank 0)?
\\ Its Jacobian is y^2 = x^3 - 20 x^2 + 80 x; the 2-isogenous curve is y^2 = x^3 + 10 x^2 + 5 x.

E1 = ellinit([0, 10, 0, 5, 0]);
E2 = ellinit([0, -20, 0, 80, 0]);
print("E1: y^2 = x^3 + 10x^2 + 5x   conductor ", ellglobalred(E1)[1], "  torsion ", elltors(E1)[2], "  ellrank ", ellrank(E1));
print("E2: y^2 = x^3 - 20x^2 + 80x  conductor ", ellglobalred(E2)[1], "  torsion ", elltors(E2)[2], "  ellrank ", ellrank(E2));
print("analytic rank E1: ", ellanalyticrank(E1)[1]);

\\ small points on the quartic
print("points (c, d, W) with gcd = 1, 0 <= d <= 2000, |c| <= 2000:");
{
for (d = 0, 2000,
  for (c = 1, 2000,
    if (gcd(c, d) == 1,
      my(v = c^4 + 10*c^2*d^2 + 5*d^4);
      if (issquare(v), print("  c = ", c, ", d = ", d, ", W = ", sqrtint(v), "   5 | d: ", d % 5 == 0)))));
}

\\ The second layer when 5 does not divide z consists of TWO relations in the pair (a, b), b = 20 s^2
\\ (Lean: firstCase_structure):
\\   (i)  M(a, b) = w^2                       [a square, not a fifth power]
\\   (ii) e^10 + 75 s^2 w^2 = R(a, b), i.e. 4 e^10 = 4 R(a,b) - 3*5*b*M(a,b) =: F(a, b)
\\ (i) alone: with c' = a + 10 s^2, d' = 10 s^2 it is  c'^4 + 10 c'^2 d'^2 + 5 d'^4 = w^2,
\\ a point of the rank 1 curve above whose second coordinate is 10 times a square.
\\ (ii) alone: F is a quintic form. Does it factor, so that a factor could be a fifth power?

M(a, b) = a^4 + 2*a^3*b + 4*a^2*b^2 + 3*a*b^3 + b^4;
R(a, b) = a^5 + 10*a^3*b^2 + 10*a^2*b^3 + 10*a*b^4 + 3*b^5;
F = 4*R('a, 'b) - 15*'b*M('a, 'b);
print("F(a, b) = ", F);
print("F(a, 1) over Q:        ", factor(subst(F, 'b, 1)));
print("F(a, 1) over Q(sqrt5): ", lift(factornf(subst(subst(F, 'b, 1), 'a, 'x), 't^2 - 5)));
print("Galois group of F(a, 1): ", polgalois(subst(F, 'b, 1)));
\\ for comparison, Fermat's own equation with 5 | z: the second coordinate 5 b M(a, b) splits
print("5 b M(a, b) over Q:    ", factor(5*'b*M('a, 'b)));

\\ Points of the quartic Y^2 = X^4 + 10 X^2 + 5 are the points (X^2, X*Y) of
\\ E1: y^2 = x^3 + 10 x^2 + 5 x, i.e. the points of E1(Q) whose x-coordinate is a square.
\\ E1(Q) = <(0,0)> + Z*G, G = (-1, 2): rank 1, torsion Z/2; the point (-9, 6) that ellrank
\\ returns is 3*G, so it is saturated first.
\\ List n*G + eps*T for 1 <= n <= 60, keep those with square x, write sqrt(x) = c'/d',
\\ and ask whether d' = 10 s^2 (relation (i) of the first case) -- other than c'/d' = 1/0.
{
my(G = ellsaturation(E1, ellrank(E1)[4], 100)[1], T = [0, 0], cnt = 0, hits = 0);
print("generator of E1(Q) modulo torsion: ", G, ",  canonical height ", ellheight(E1, G));
for (n = 1, 60,
  for (eps = 0, 1,
    my(P = elladd(E1, ellmul(E1, G, n), if (eps, T, [0])));
    if (P != [0] && issquare(P[1]),
      my(X = sqrtint(numerator(P[1])) / sqrtint(denominator(P[1])), c = numerator(X), d = denominator(X));
      cnt++;
      my(ok = (d % 10 == 0) && issquare(d / 10));
      if (ok, hits++);
      if (n <= 8 || ok, print("  n = ", n, ", eps = ", eps, ": c'/d' = ", if (#Str(X) < 60, X, Str("(", #Str(c), " digits)/(", #Str(d), " digits)")),
        "   d' = 10 s^2: ", ok)))));
print("points of the quartic among n*G + eps*T, 1 <= n <= 60: ", cnt, ";  with d' = 10 s^2: ", hits);
}

\\ Identities behind the statements above, in the pairs (t^2 = t + 1 is the golden number):
\\  * the fifth power of the pair (a, b) is (R(a, b), 5 b M(a, b));
\\  * F(a, b) is the trace of eta^3 * (conjugate of (a, b))^5 -- a unit that is not a fifth power
\\    stands in front, which is why F does not split;
\\  * factoring directly on (x, y), x^4 - x^3 y + x^2 y^2 - x y^3 + y^4 = N(x^2 + y^2, -x y), gives
\\    the same pair up to the unit eta^2: (u^2 + 3 v^2, 4 v^2) = eta^2 * (x^2 + y^2, -x y).
{
my(g = Mod('t, 't^2 - 't - 1), cj = (z -> subst(lift(z), 't, 1 - g)), be = 'a + 'b*g, u = 'u, v = 'v);
print("(a, b)^5 = (R, 5 b M):                       ", lift(be^5) == R('a, 'b) + 5*'b*M('a, 'b)*'t);
print("F = trace(eta^3 * conj(a, b)^5):             ", lift(g^3*cj(be)^5 + cj(g^3*cj(be)^5)) == F);
print("(u^2+3v^2, 4v^2) = eta^2 * (x^2+y^2, -xy):   ", lift(g^2*((u+v)^2 + (u-v)^2 - (u+v)*(u-v)*g)) == (u^2 + 3*v^2) + 4*v^2*'t);
}
