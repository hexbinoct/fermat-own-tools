\\ Path V: is there a relation of Fermat's shape among the two-factor quantities?
\\
\\ For an odd prime p the cofactor of x + y in x^p + y^p splits into two conjugate factors P, Pb
\\ of degree n = (p-1)/2 over the quadratic field Q(sqrt(+-p)); together with s = x + y these are
\\ the three quantities that the two-factor template of RECONSTRUCTION.md turns into p-th powers.
\\ A descent of Fermat's shape needs a relation  c1*M1 + c2*M2 + c3*M3 = 0  between three
\\ monomials in s, P, Pb. By the abc theorem for polynomials (Mason-Stothers) and coprimality,
\\ such a relation can only be   a*s^(n*j) + b*P^j + c*Pb^j = 0   with n*j <= p - 2, so j = 1:
\\        a*s^n + b*P + c*Pb = 0.
\\ This script tests, for each p, whether s^n lies in the span of P and Pb (y = 1), and at 7
\\ also the case j = 2 that the one-variable form of the theorem leaves open.
\\
\\ It also prints P and Pb at x = 0 and x = 1. Where the two agree at both points (P = Pb = 1 at
\\ x = 0; P = Pb = +-1 at x = 1), no relation can exist, by subtracting the two evaluations:
\\ a*(2^(n*j) - (+-1)^j) = 0. That is the proof formalised for 7 in Fermat/Seven/NoRelation.lean;
\\ it applies to every p = 3 mod 4 from 7 on and to every p = 1 mod 8 (proved on paper, see
\\ JOURNAL.md entry 35). For p = 5 mod 8 the values at x = 1 differ, a relation exists at 5,
\\ and for 13, 29, 37 the rank computation below says there is none.
\\
\\ Run:  gp -q experiments/path_v_trinomial.gp < /dev/null

rel(p) = {
  my(n = (p - 1) / 2, ps = if (p % 4 == 1, p, -p), K, f, fa, P, Pb, M);
  K = nfinit(w^2 - ps);
  f = (x^p + 1) / (x + 1);
  fa = nffactor(K, f);
  if (matsize(fa)[1] != 2, error("expected two factors"));
  P = fa[1, 1]; Pb = fa[2, 1];
  M = matrix(n + 1, 3, i, j, polcoeff([(x + 1)^n * Mod(1, K.pol), P, Pb][j], i - 1));
  [matrank(M), P, Pb];
}

{
forprime (p = 3, 43,
  my(r = rel(p));
  print("p = ", p, " (", p % 8, " mod 8)  degree ", (p - 1) / 2, "  rank of [s^n, P, Pb] = ", r[1],
        if (r[1] < 3, "   a relation exists", "   no relation"),
        "   at 0: ", lift(subst(r[2], x, 0)), ", ", lift(subst(r[3], x, 0)),
        "   at 1: ", lift(subst(r[2], x, 1)), ", ", lift(subst(r[3], x, 1)));
);
}

{
my(r = rel(7), P = r[2], Pb = r[3], M);
print("p = 7:  P  = ", lift(P));
print("        Pb = ", lift(Pb));
M = matrix(7, 3, i, j, polcoeff([(x + 1)^6 * Mod(1, w^2 + 7), P^2, Pb^2][j], i - 1));
print("p = 7, j = 2:  rank of [s^6, P^2, Pb^2] = ", matrank(M));
}
