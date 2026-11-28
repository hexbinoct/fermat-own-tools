\\ Path G: is there a hidden low-dimensional piece in the symmetric quotient of x^n+y^n+z^n=0 ?
\\
\\ The quotient by permutations of x,y,z is the curve P_n(s,p,q) = 0 (s,p,q the symmetric
\\ functions). On s = 1 it is the affine curve P_n(1,p,q) = 0. We count its points over F_{l^k},
\\ add the points with s = 0, and build the numerator L(T) of the zeta function.
\\ A factor of L of degree 2d over Q reflects a d-dimensional piece of the Jacobian; an
\\ irreducible L of degree 2g means there is no smaller piece at all (in particular no
\\ "quartic = square" curve to descend on).

powersum(n) = {
  my(P = vector(n+1));   \\ P[k+1] = p_k with s = 1
  P[1] = 3; P[2] = 1; P[3] = 1 - 2*'p;
  for (k = 3, n, P[k+1] = P[k] - 'p*P[k-1] + 'q*P[k-2]);
  P[n+1];
}

affcount(F, l, k) = {
  my(g = ffgen([l, k], 't), z = ffprimroot(g), N = 0, a, f, fa);
  \\ a runs over all elements of the field
  for (i = 0, l^k - 1,
    a = if (i == 0, 0*g, z^i);
    f = subst(F, 'p, a);
    if (f == 0, N += l^k; next);
    if (poldegree(f) == 0, next);
    fa = factor(f * g^0);
    for (j = 1, #fa~, if (poldegree(fa[j,1]) == 1, N++));
  );
  N;
}

Lpoly(n, l, genus, ninf) = {
  my(F = powersum(n), Nk = vector(genus), S = vector(genus), c = vector(genus), q, L);
  for (k = 1, genus, Nk[k] = affcount(F, l, k) + ninf; S[k] = l^k + 1 - Nk[k]);
  \\ Newton: c_k = elementary symmetric functions of the Frobenius eigenvalues
  for (k = 1, genus, c[k] = (sum(i = 1, k-1, (-1)^(i-1) * c[k-i] * S[i]) + (-1)^(k-1) * S[k]) / k);
  L = 1 + sum(k = 1, genus, (-1)^k * c[k] * 'T^k);
  L += sum(k = 0, genus-1, l^(genus-k) * polcoeff(L, k, 'T) * 'T^(2*genus-k));
  print("n=", n, " over F_", l, ": point counts ", Nk);
  print("   L(T) = ", L);
  print("   factor degrees: ", apply(poldegree, factor(L)[,1]~));
  L;
}

\\ genus of the quotient: 1 for n=7, 5 for n=11, 8 for n=13
\\ points with s=0: 2 for n=7 (the line s=0 is tangent at the cube-root-of-unity points), 3 otherwise
Lpoly(7, 5, 1, 2);
Lpoly(11, 5, 5, 3);
Lpoly(13, 5, 8, 3);
