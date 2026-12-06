\\ Path K: exponent 11 through numbers with ten whole-number components.
\\
\\ Data for Fermat/Eleven/PID.lean. Nothing here is trusted by the proof: Lean re-checks the
\\ two cofactor identities and the root modulo 23.
\\
\\ Run:  gp -q experiments/path_k_eleven.gp < /dev/null

Phi = polcyclo(11, 'z);
K = bnfinit(Phi, 1);
print("class number of the 11th cyclotomic field: ", K.no);
print("Minkowski bound: ", (4/Pi)^5 * 10!/10^10 * sqrt(11^9));

\\ Which primes up to 58 have a prime factor of norm at most 58?
{
forprime (q = 2, 58,
  if (q == 11, print("  11: ramified, the prime above it is (z - 1)"); next);
  f = znorder(Mod(q, 11));
  if (q^f <= 58, print("  ", q, ": residue degree ", f, ", norm ", q^f)));
}

\\ Numbers 1 + z + z^j of norm 23, and the root of Phi modulo 23 at which each vanishes.
{
for (j = 2, 10,
  a = 1 + z + z^j;
  n = polresultant(Phi, a);
  if (abs(n) == 23,
    for (c = 2, 22,
      if (lift(Mod(c, 23)^11) == 1 && lift(Mod(subst(a, z, c), 23)) == 0,
        print("  alpha = ", a, "  norm ", n, "  vanishes at z = ", c, " mod 23")))));
}

\\ The cofactors used in the Lean file, for alpha = 1 + z + z^3 and the root 4.
a = 1 + z + z^3;
c = 4;
b = lift(Mod(23, Phi) / Mod(a, Phi));
g = lift(Mod(z - c, Phi) / Mod(a, Phi));
print("beta  (23 = alpha * beta):     ", b);
print("gamma (z - 4 = alpha * gamma): ", g);
q1 = (a*b - 23) / Phi;
q2 = (a*g - (z - c)) / Phi;
print("alpha*beta - 23       = (", q1, ") * Phi");
print("alpha*gamma - (z - 4) = (", q2, ") * Phi");
