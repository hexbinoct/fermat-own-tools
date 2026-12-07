\\ x^5 + y^5 = 2 z^5, 5 not dividing z: exact checks of the identities and local facts used by
\\ the descent in Fermat/Zeta5/Descent.lean (numbers a + b z + c z^2 + d z^3, z^5 = 1).
\\ The Lean file proves all of this; the script is the scratch work that found the statements,
\\ kept so that the route can be re-read without Lean.

T = x^4 + x^3 + x^2 + x + 1;
z = Mod(x, T);
gold = -(z^2 + z^3);               \\ the golden number
lam = 1 - z;
cj(a) = subst(lift(a), x, z^4);
val(a) = if (a == 0, 10^6, valuation(norm(a), 5));     \\ exponent of lam
rnd() = sum(i = 0, 3, (random(201) - 100) * z^i);
rreal() = (random(201) - 100) + (random(201) - 100) * gold;

{
print("A. 1/(1 + z) = -z - z^3: ", 1/(1 + z) == -z - z^3,
      ";  z^2 + z^3 = -eta, z + z^4 = eta - 1 (units): ", z^2 + z^3 == -gold && z + z^4 == gold - 1);
}

\\ B. step 4: X = E5 + V, Y = E5 - V  =>  X + zY = (1 + z) E5 + lam V,  zX + Y = (1 + z) E5 - lam V
{
my(ok = 1);
for (i = 1, 200,
  my(E5 = rreal(), V = rreal(), X = E5 + V, Y = E5 - V);
  if (X + z*Y != (1 + z)*E5 + lam*V || z*X + Y != (1 + z)*E5 - lam*V, ok = 0));
print("B. X + zY = (1 + z)E^5 + lam V and zX + Y = (1 + z)E^5 - lam V: ", ok);
}

\\ C. step 6: rho_k = z^(2k) (al + z^k conj(al))
{
my(ok = 1);
for (i = 1, 200,
  my(al = rnd(), be = cj(al), rho = vector(5, k, z^(2*(k-1)) * (al + z^(k-1) * be)));
  for (k = 1, 5, if (cj(rho[k]) != rho[k], ok = 0));
  if (prod(k = 1, 5, rho[k]) != al^5 + be^5, ok = 0);
  if (rho[2] + rho[5] != (z^2 + z^3) * rho[1], ok = 0);
  if (rho[3] + rho[4] != (z + z^4) * rho[1], ok = 0);
  if (rho[2] - rho[5] != z^2 * lam * (al - be), ok = 0);
  if (rho[3] - rho[4] != (z^4 - z) * (al - be), ok = 0));
print("C. rho_k real; product = al^5 + conj(al)^5; rho_1 + rho_4 = (z^2 + z^3) rho_0;");
print("   rho_2 + rho_3 = (z + z^4) rho_0; rho_1 - rho_4 = z^2 lam (al - conj al);");
print("   rho_2 - rho_3 = (z^4 - z)(al - conj al): ", ok);
}

\\ D. Kummer's lemma for 5: among z^k eta^r, which are whole numbers modulo lam^3?
{
my(L = List());
for (k = 0, 4, for (r = 0, 4,
  my(e = z^k * gold^r, hit = 0);
  for (c = 0, 4, if (val(e - c) >= 3, hit = 1));
  if (hit, listput(L, [k, r]))));
print("D. (k, r) with z^k eta^r congruent to a whole number modulo lam^3: ", Vec(L),
      "   (expected: only [0, 0]);  eta^5 = ", lift(gold^5), ", (eta - 1)^5 = ", lift((gold - 1)^5));
}

\\ E. the count modulo 25
{
my(bad = 0);
for (a = 0, 24, for (b = 0, 24, for (c = 0, 24,
  if (c % 5 && (a^5 + b^5 - 2*c^5) % 25 == 0 && (a - b) % 5, bad++))));
print("E. a^5 + b^5 = 2c^5 mod 25 with 5 not dividing c and a != b mod 5: ", bad, " cases");
}

\\ F. the lower bound of step 5, seen from the whole numbers: is 25 | x - y forced by congruences?
\\    No: modulo 5^4 there are solutions with x - y exactly divisible by 5.
{
my(n = 0, m = 5^4);
for (xx = 1, m - 1, if (xx % 5,
  my(yy = (xx + 5) % m, w = Mod(xx, m)^5 + Mod(yy, m)^5);
  if (ispower(w / 2, 5), n++)));
print("F. residues x mod 5^4 for which (x, x + 5) solves x^5 + y^5 = 2z^5 modulo 5^4: ", n,
      "   (so 25 | x - y is not a congruence fact; the descent proves it through the units)");
}

\\ G. division with remainder: rounding each component fails at (-1 + z + z^2 - z^3)/2
print("G. norm of (-1 + z + z^2 - z^3)/2 = ", norm((-1 + z + z^2 - z^3)/2), "  (> 1)");

\\ H. the obvious solution X = Y = Z = 1 under one step: al = 1, rho = (2, -eta, eta-1, eta-1, -eta)
{
my(al = 1, be = 1, rho = vector(5, k, z^(2*(k-1)) * (al + z^(k-1) * be)));
print("H. for X = Y = 1: rho = ", lift(rho), ";  the step returns X' = Y' = Z' = 1.");
}
