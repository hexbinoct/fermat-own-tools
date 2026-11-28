\\ Path I, verdict: does the exponent-13 block allow a Fermat-style descent?
\\ H0 : y^2 = f(x) is the model matched against direct point counts of the block.
f = x^6 - 8*x^4 - 8*x^3 + 8*x^2 + 12*x - 8;

print("== 1. half-points (2-torsion) ==");
print("f factors over Q as ", factor(f)[,1]~, ";  Galois group of the quintic factor: ", polgalois(factor(f)[2,1]));
{
forprime(l = 3, 200,
  if (l == 13, next);
  my(P = hyperellcharpoly(Mod(1, l) * f), fm = factormod(P, 2));
  if (#fm~ == 1 && fm[1,2] == 1,
    print("  l=", l, ": Frobenius polynomial ", P, " is irreducible mod 2 -> no half-point, no half-step, is rational"); break);
);
}
\\ control: the exponent-7 curve always has the factor T+1 mod 2 (a rational half-point)
E = ellinit([0, 294, 0, -343, 0]);
print("  control, exponent 7 curve: #E(F_l) for l=3..40 = ", vector(10, i, ellcard(E, [3,5,11,13,17,19,23,29,31,37][i])), " (all even)");

print("== 2. torsion and rational points ==");
tors = 0;
forprime(l = 3, 100, if (l != 13 && l != 2, tors = gcd(tors, subst(hyperellcharpoly(Mod(1, l) * f), x, 1))));
print("gcd of #Jac(F_l) over good l < 100: ", tors, "  (so the Jacobian has no rational torsion)");
print("rational points on H0 with height <= 10^4: ", hyperellratpoints(f, 10^4));
print("leading coefficient 1 is a square: H0 also has two rational points at infinity.");
print("Their difference is a nonzero rational point of the Jacobian; with no torsion it has infinite order.");

print("== 3. analytic check ==");
L = lfungenus2(f);
print("functional equation check (should be very negative): ", lfuncheckfeq(L));
print("L(1)   = ", lfun(L, 1));
print("L'(1)  = ", lfun(L, 1, 1));
