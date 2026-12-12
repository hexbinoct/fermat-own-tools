"""Path AB: a bound for unique factorisation from counting short numbers (pigeonhole), between
Hermite's bound and Minkowski's.

Real numbers at p on n = (p - 1)/2 components (path_x_real.py), trace form
T(x) = p*sum x_i^2 - 2*(sum x_i)^2, norm Nm, with n^n Nm(x)^2 <= T(x)^n.

Pigeonhole. Let I be an ideal of index N and r such that more than N numbers have T <= r.
Two of them are congruent modulo I; their difference d is in I, is not 0 and has
T(d) <= 2T(x) + 2T(y) <= 4r, so |Nm d| <= (4r/n)^(n/2). If that is at most M*N, the ideal is
principal as soon as the maximal ideals of index at most M are (Fermat/Lattice/Principal.lean,
isPrincipal_of_small).

Two stages. Hermite's inequality (proved in Fermat/Lattice/) already reduces "every ideal is
principal" to the maximal ideals of index at most Hermite's bound MH. Those of index at most M
are looked up in a table. For those between M and MH the pigeonhole is applied. So only the
indices N <= MH occur, hence only finitely many radii r, and what is needed is the exact
number C(r) of x with T(x) <= r for r up to the first one with C(r) > MH.

The count. Write x = y + k*(1, ..., 1) with -n/2 < S(y) <= n/2 (S = sum of the components;
k is then determined by x). Then T(x) = T(y) + 2*k*S(y) + n*k^2 (because p - 2n = 1), and
T(y) >= p*A(y) - n^2/2 with A = sum of the squares, so y lies in a small ball. With
c(A, S) = number of y in Z^n with sum of squares A and sum S (a recurrence over the n
coordinates),

    C(r) = sum over k, A, S with -n/2 < S <= n/2 and p*A - 2*S^2 + 2*k*S + n*k^2 <= r of c(A, S).

Output: the first values of C, and the least M (a value of C) such that for every level
r_k with M <= C(r_(k-1)) <= MH:  (4*r_k/n)^(n/2) <= M * C(r_(k-1)).  The table then has to
reach M.

Exact integer arithmetic (n even; for n odd the same with -n/2 <= S <= n/2 and half-integer
powers, not done here). Run:  python3 experiments/path_ab_count.py [p]   (default 37; 29 too)
"""
import sys
from fractions import Fraction
from math import isqrt

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from path_x_real import hermite_bound


def fibres(n, amax):
    """c[(A, S)] = number of y in Z^n with sum y_i^2 = A <= amax and sum y_i = S."""
    V = isqrt(amax)
    c = {(0, 0): 1}
    for _ in range(n):
        new = {}
        for (A, S), m in c.items():
            for v in range(-V, V + 1):
                a = A + v * v
                if a <= amax:
                    new[(a, S + v)] = new.get((a, S + v), 0) + m
        c = new
    return c


def levels(p, rmax):
    """The pairs (r, C(r)) for the values r <= rmax of T, increasing."""
    n = (p - 1) // 2
    assert n % 2 == 0
    half = n // 2
    amax = (rmax + 2 * half * half) // p + 1
    cnt = {}
    for (A, S), m in fibres(n, amax).items():
        if not -half < S <= half:
            continue
        ty = p * A - 2 * S * S
        for k in range(-isqrt(rmax) - 2, isqrt(rmax) + 3):
            t = ty + 2 * k * S + n * k * k
            if t <= rmax:
                cnt[t] = cnt.get(t, 0) + m
    cum, C = [], 0
    for t in sorted(cnt):
        C += cnt[t]
        cum.append((t, C))
    return n, cum


def main():
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 37
    MH = hermite_bound(p)[0]
    n = (p - 1) // 2
    rmax = 100
    while True:
        n, cum = levels(p, rmax)
        if cum[-1][1] > MH:
            break
        rmax += 100
    print(f"p = {p}, n = {n}: Hermite's bound {MH}; C(r) for the first values of T: {cum[:8]}")
    k_last = next(k for k, (_, C) in enumerate(cum) if C > MH)
    print(f"  first level with C > Hermite's bound: r = {cum[k_last][0]}, C = {cum[k_last][1]}")
    best, sm = None, Fraction(0)
    for k in range(k_last, 0, -1):
        r, nlow = cum[k][0], cum[k - 1][1]
        sm = max(sm, Fraction((4 * r) ** (n // 2), n ** (n // 2) * nlow))
        if sm <= nlow:
            best = (nlow, cum[k - 1][0], float(sm), k_last - k + 1)
        else:
            break
    M, r0, ratio, nlev = best
    print(f"  bound for the table: M = {M} = C({r0}); largest (4r/n)^(n/2)/C(previous r) above it:"
          f" {ratio:.6g}; levels used: {nlev}")


if __name__ == "__main__":
    main()
