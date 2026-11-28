"""Path F: use the symmetry of x^n + y^n + z^n = 0.

Write the power sum in the elementary symmetric functions
    s = x+y+z,  p = xy+yz+zx,  q = xyz     (Girard 1629 / Newton).
The equation becomes a polynomial relation P_n(s, p, q) = 0 of weighted degree n
(weights 1, 2, 3), so its degree in q is at most n/3.

  n = 5 : linear in q      -> q is a rational function of s, p
  n = 7 : quadratic in q   -> discriminant must be a square: "quartic = square"
  n >= 11: degree >= 3 in q -> no such collapse

For n = 7 this script derives the quartic and verifies the identity
    7 U^2 = 7 m^4 + 42 m^2 s^4 - s^8 + 64 s (x^7 + y^7 + z^7)
with m = x^2+y^2+z^2 and U = 4(2 s q + s^4 - 3 s^2 p + p^2).
"""
from sympy import symbols, expand, Poly, factor, discriminant, simplify

x, y, z, s, p, q = symbols("x y z s p q")


def power_sum(n):
    """p_n in terms of s, p, q via Newton's recurrence."""
    P = {0: 3, 1: s, 2: s**2 - 2 * p}
    for k in range(3, n + 1):
        P[k] = expand(s * P[k - 1] - p * P[k - 2] + q * P[k - 3])
    return P[n]


def main():
    for n in [5, 7, 11, 13]:
        Pn = power_sum(n)
        print(f"n={n:2d}: degree in q = {Poly(Pn, q).degree()}")
        if n <= 7:
            print("      P =", Poly(Pn, q).as_expr())
    P7 = power_sum(7)
    D = factor(discriminant(Poly(P7, q)))
    print("\nn=7 discriminant in q:", D)

    S, Pp, Q = x + y + z, x * y + y * z + z * x, x * y * z
    m = x**2 + y**2 + z**2
    U = 4 * (2 * S * Q + S**4 - 3 * S**2 * Pp + Pp**2)
    lhs = 7 * U**2
    rhs = 7 * m**4 + 42 * m**2 * S**4 - S**8 + 64 * S * (x**7 + y**7 + z**7)
    print("identity 7U^2 = 7m^4 + 42 m^2 s^4 - s^8 + 64 s (x^7+y^7+z^7):", expand(lhs - rhs) == 0)

    print("\nsmall search for U^2 = m^4 + 294 m^2 k^2 - 343 k^4 with k != 0:")
    from math import isqrt
    hits = []
    for k in range(1, 400):
        for mm in range(0, 4000):
            v = mm**4 + 294 * mm**2 * k**2 - 343 * k**4
            if v >= 0:
                r = isqrt(v)
                if r * r == v:
                    hits.append((mm, k, r))
    print("  solutions:", hits[:10], "(none)" if not hits else "")


if __name__ == "__main__":
    main()
