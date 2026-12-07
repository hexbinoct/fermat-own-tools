\\ x^5 + y^5 = 2 z^5, the case 5 does not divide z: checks for the route through numbers with
\\ FOUR whole-number components (fifth roots of unity, z^4 + z^3 + z^2 + z + 1 = 0).
\\ This route is derived on paper only (see the header of Fermat/Other/FiveTwo.lean and the
\\ report); nothing here is a proof. The script checks the identities and the local facts
\\ that the paper argument uses, by exact computation.

T = x^4 + x^3 + x^2 + x + 1;
z = Mod(x, T);
gold = -(z^2 + z^3);                \\ the golden number: gold^2 = gold + 1
lam = 1 - z;                       \\ the prime above 5: lam^4 = 5 * unit
cj(a) = subst(lift(a), x, z^4);    \\ complex conjugation z -> 1/z
val(a) = if (a == 0, 10^6, valuation(norm(a), 5));   \\ exponent of lam in a

print("A. eta^2 = eta + 1: ", gold^2 == gold + 1, ";  2 stays prime (T irreducible mod 2): ", polisirreducible(T * Mod(1, 2)));
print("B. 1 + z = -z^3 * eta: ", 1 + z == -z^3 * gold);

tau = (1 - z) / (1 + z);
print("C. tau = (1 - z)/(1 + z): conj(tau) = -tau: ", cj(tau) == -tau, ";  tau^2 = -(5 - 2 sqrt5): ", tau^2 == -(5 - 2*(2*gold - 1)), ";  exponent of lam in tau: ", val(tau));

\\ D. x + z y = (1 + z)(u + v tau) with x = u + v, y = u - v, and the norm to the golden numbers
{
my(ok = 1);
for (i = 1, 200,
  my(u = random(2001) - 1000, v = random(2001) - 1000, X = u + v, Y = u - v);
  if (X + z*Y != (1 + z) * (u + v*tau), ok = 0);
  if ((u + v*tau) * (u - v*tau) != u^2 + (5 - 2*(2*gold - 1)) * v^2, ok = 0));
print("D. x + z y = (1 + z)(u + v tau) and (u + v tau)(u - v tau) = u^2 + (5 - 2 sqrt5) v^2: ", ok);
}

\\ E. fifth powers of numbers prime to lam are whole numbers modulo lam^6
{
my(bad = 0, tot = 0);
forvec (a = [[1, 4], [0, 4], [0, 4], [0, 4], [0, 4], [0, 4]],
  my(al = sum(i = 1, 6, a[i] * lam^(i - 1)));
  tot++;
  if (val(al^5 - a[1]^5) < 6, bad++));
print("E. alpha^5 = a0^5 modulo lam^6 for all ", tot, " classes alpha modulo lam^6 prime to lam: failures ", bad);
}

\\ F. which units +- z^j eta^i are whole numbers modulo 5 (= lam^4)? Only fifth powers should be.
{
my(L = List());
for (j = 0, 4, for (i = 0, 4,
  my(e = z^j * gold^i, hit = 0);
  for (c = 1, 4, if (val(e - c) >= 4, hit = 1));
  if (hit, listput(L, [j, i]))));
print("F. (j, i) with z^j eta^i congruent to a whole number modulo 5: ", Vec(L), "   (expected: only [0, 0])");
my(L2 = List());
for (j = 0, 4, if (val(z^(2*j) - 1) >= 2, listput(L2, j)));
print("   j with z^(2j) = 1 modulo lam^2: ", Vec(L2), "   (expected: only 0)");
}

\\ G. the second kind of step: alpha^5 + conj(alpha)^5 splits into five factors in the golden numbers
{
my(ok = 1, cs = List());
for (k = 1, 4, listput(cs, z^(3*k) + z^(-3*k)));
for (t = 1, 200,
  my(al = sum(i = 0, 3, (random(201) - 100) * z^i), be = cj(al), rho = vector(5, k, z^(-3*(k-1)) * al + z^(3*(k-1)) * be));
  for (k = 1, 5, if (cj(rho[k]) != rho[k], ok = 0));
  if (prod(k = 1, 5, rho[k]) != al^5 + be^5, ok = 0);
  for (k = 1, 4, if (rho[k + 1] + rho[5 - k + 1] != cs[k] * rho[1], ok = 0)));
print("G. rho_k = z^(-3k) alpha + z^(3k) conj(alpha) is real, prod rho_k = alpha^5 + conj(alpha)^5,");
print("   rho_k + rho_(-k) = c_k rho_0: ", ok, ";  c_k = ", Vec(cs), ",  -eta = ", -gold, ", eta - 1 = ", gold - 1);
}

\\ H. 2 * (fifth power) is not a fifth power modulo 25 (used to put the factor 2 in rho_0)
{
my(H = Set(vector(20, a, if (a % 5, lift(Mod(a, 25)^5), 1))));
print("H. fifth powers of units modulo 25: ", H, ";  doubles: ", Set(apply(t -> (2*t) % 25, H)), ";  common: ", setintersect(H, Set(apply(t -> (2*t) % 25, H))));
}
