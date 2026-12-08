\\ Path T: does division with remainder by the trace form work for the real half?
\\
\\ The real numbers built from a p-th root of unity have the basis theta_j = zeta^j + zeta^-j,
\\ j = 1..n, n = (p-1)/2, and Tr(x^2) = p*sum(a_j^2) - 2*(sum a_j)^2 in these coordinates.
\\ The inequality of the means gives |N(y)| <= (Tr(y^2)/n)^(n/2), so division with remainder
\\ follows by this argument if every point is at squared distance below n from the lattice.
\\ This script measures the squared distance of the test point t_i = (2i-1)/(2n) (and of a
\\ few thousand random points) by brute force over a box of lattice points.
\\ It does not compute the covering radius; one point at distance >= n already shows that the
\\ argument fails, as it does at 13.  (It does not show that division with remainder fails.)
\\
\\ Run:  gp -q experiments/path_t_trace_euclid.gp < /dev/null

form(p, v) = p * sum(i = 1, #v, v[i]^2) - 2 * vecsum(v)^2;

\\ squared distance from t to the lattice, searching a in [-R, R]^n around round(t)
dist(p, t, R) = {
  my(n = #t, best = oo, a = vector(n), d);
  forvec (e = vector(n, i, [-R, R]),
    d = form(p, vector(n, i, t[i] - round(t[i]) - e[i]));
    if (d < best, best = d));
  best;
}

{
forprime (p = 5, 13,
  my(n = (p - 1) / 2, t = vector(n, i, (2 * i - 1) / (2 * n)), d, worst = 0, r);
  d = dist(p, t, 2);
  setrand(1);
  for (k = 1, if (p == 13, 300, 2000),
    r = dist(p, vector(n, i, random(1000) / 1000), 2);
    if (r > worst, worst = r));
  print("p = ", p, "  n = ", n, "  limit ", n, "  test point at squared distance ", d,
        " = ", precision(1. * d, 9), "  worst of the random points ", precision(1. * worst, 9));
);
}
