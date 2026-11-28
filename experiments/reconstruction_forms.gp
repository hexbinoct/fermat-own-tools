\\ Reconstruction, two-factor template: x^p + y^p = (x + y) * Q(x, y).
\\
\\ (a) Step 3: 4*Q(x, y) = Y^2 - ps*Z^2 with ps = +-p and Y, Z integer forms of degree (p-1)/2.
\\     Found by splitting the cyclotomic polynomial over the square root of ps.
\\ (b) Step 4: "a value of this form that is a p-th power comes from a p-th power of a pair"
\\     holds (up to units and halves) exactly when p does not divide the class number h of the
\\     form's number system. Tabulate h and test p | h.

twoforms(p) = {
  my(ps = (-1)^((p-1)/2) * p, F, A, Y, Z, Q);
  F = nffactor(nfinit('t^2 - ps), polcyclo(p, 'x));
  A = lift(F[1, 1]);                         \\ A = (Y + Z*t)/2 with x^p - 1 version
  Y = 2 * polcoeff(A, 0, 't); Z = 2 * polcoeff(A, 1, 't);
  if (4 * polcyclo(p, 'x) != Y^2 - ps * Z^2, error("identity fails at ", p));
  if (denominator(content(Y)) != 1 || denominator(content(Z)) != 1, error("non-integer form at ", p));
  \\ pass to x^p + y^p: Q(x, y) = Phi_p(-x/y) * y^(p-1)
  Q = subst(polcyclo(p, 'x), 'x, -'x);
  Y = subst(Y, 'x, -'x); Z = subst(Z, 'x, -'x);
  if (4 * Q != Y^2 - ps * Z^2, error("identity fails after sign change at ", p));
  [ps, Y, Z];
}

print("== (a) the two forms, written for y = 1 ==");
{
forprime(p = 3, 31,
  my(v = twoforms(p));
  if (p <= 7,
    print("p=", p, ":  4*Q = Y^2 - (", v[1], ")*Z^2,  Y = ", v[2], ",  Z = ", v[3]),
    print("p=", p, ":  4*Q = Y^2 - (", v[1], ")*Z^2,  degree of Y = ", poldegree(v[2]), ", degree of Z = ", poldegree(v[3])));
);
}

print("== (b) class number h of the form Y^2 - ps*Z^2, and whether p divides it ==");
{
my(bad = List(), worst = 0, wp = 0, nontriv = List());
forprime(p = 3, 10^5,
  my(ps = (-1)^((p-1)/2) * p, h = quadclassunit(ps).no);
  if (h % p == 0, listput(bad, p));
  if (h / p > worst, worst = h / p; wp = p);
  if (p < 100 && h > 1, listput(nontriv, [p, ps, h]));
);
print("primes p < 100 where factorisation of pairs is NOT unique [p, ps, h]: ", Vec(nontriv));
print("primes p < 10^5 with p | h: ", Vec(bad));
print("largest h/p for p < 10^5: ", worst * 1., " at p = ", wp);
}

print("== (c) full-splitting template: primes p < 160 dividing a Bernoulli numerator B_2k, 2k <= p-3 ==");
print("    (classical criterion for the p-th power lemma to fail; compare with the list of primes");
print("     where path_h_unit_lemma.py found the unit lemma failing: 37 59 67 101 103 131 149 157)");
{
my(irr = List());
forprime(p = 3, 160,
  for (k = 1, (p - 3) / 2, if (numerator(bernfrac(2 * k)) % p == 0, listput(irr, p); break)));
print("    ", Vec(irr));
}

print("== (b') p = 1 mod 4: the form has infinitely many units, so the lemma only holds up to a unit ==");
{
forprime(p = 5, 60,
  if (p % 4 == 1, print("p=", p, ": fundamental unit of Y^2 - ", p, "*Z^2 = 4 is ", lift(quadunit(p))));
);
}
