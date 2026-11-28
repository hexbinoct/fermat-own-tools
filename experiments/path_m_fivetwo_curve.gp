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
