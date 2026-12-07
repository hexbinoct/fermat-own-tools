"""Path P, shared module: exact arithmetic in the real numbers of the ten-component system.

z is an 11th root of unity.  The numbers fixed by z -> 1/z ("real" numbers) are the integer
combinations of

    t_k = z^k + z^(-k),   k = 1..5,        t_1 + ... + t_5 = -1,

so a real number is a 5-tuple of integers (x_1..x_5) = sum x_k t_k, and 1 = (-1,-1,-1,-1,-1).
Product rule: t_i t_j = t_(i+j) + t_(i-j), with t_0 = 2, t_(-k) = t_k, t_(11-k) = t_k.

Everything in this module is integer (or Fraction) arithmetic, except `emb`, which gives the five
real values of a number (z -> exp(2 pi i j / 11), j = 1..5) in floating point and is used only to
*search* for certificates, never to verify them.

    T(x)  = sum of the squares of the five real values = 11 sum x_k^2 - 2 (sum x_k)^2
          = 2 sum_{i<j} (x_i - x_j)^2 + sum x_k^2            (positive, >= 5 unless x = 0)
    N(x)  = product of the five real values (an integer; units are N = +1 or -1)

The known units ("cyclotomic"):  eta_a = (z^a - z^-a)/(z - z^-1),  a = 2, 3, 4, 5:
    eta_2 = t_1,  eta_3 = 1 + t_2,  eta_4 = t_1 + t_3,  eta_5 = 1 + t_2 + t_4.
"""
from fractions import Fraction
from math import cos, pi

P = 11
H = 5


def idx(k):
    """t_k for any integer k: index in 1..5, or 0 for t_0 = 2."""
    k %= P
    return min(k, P - k)


# multiplication table: MT[i][j] = list of (index, coefficient)
def _table():
    tab = [[None] * H for _ in range(H)]
    for i in range(1, H + 1):
        for j in range(1, H + 1):
            v = [0] * H
            for k in (idx(i + j), idx(i - j)):
                if k == 0:
                    for m in range(H):
                        v[m] -= 2            # t_0 = 2 = -2 (t_1 + ... + t_5)
                else:
                    v[k - 1] += 1
            tab[i - 1][j - 1] = v
    return tab


MT = _table()
ONE = (-1, -1, -1, -1, -1)
ZERO = (0, 0, 0, 0, 0)


def mul(x, y):
    r = [0] * H
    for i in range(H):
        if x[i]:
            for j in range(H):
                if y[j]:
                    c = x[i] * y[j]
                    v = MT[i][j]
                    for m in range(H):
                        r[m] += c * v[m]
    return tuple(r)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def neg(x):
    return tuple(-a for a in x)


def scal(c, x):
    return tuple(c * a for a in x)


def gal(x, g):
    """the substitution z -> z^g  (t_k -> t_(gk))."""
    r = [0] * H
    for k in range(1, H + 1):
        r[idx(g * k) - 1] += x[k - 1]
    return tuple(r)


TAU = 2          # z -> z^2 generates the five substitutions of the real numbers (2 has order 10)


def tau(x, d=1):
    return gal(x, pow(TAU, d % 5, P))


def trace(x):
    """sum of the five real values of x: each t_k has trace -1."""
    return -sum(x)


def T(x):
    s = sum(x)
    return 11 * sum(a * a for a in x) - 2 * s * s


def power(x, n):
    r = ONE
    while n:
        if n & 1:
            r = mul(r, x)
        x = mul(x, x)
        n >>= 1
    return r


def norm(x):
    """product of the five substitutions; the result is a rational integer c = c * 1."""
    r = x
    for d in range(1, 5):
        r = mul(r, tau(x, d))
    c = -r[0]
    assert r == scal(c, ONE), r
    return c


def inv_unit(x):
    """inverse of a unit: N(x) * (product of the other four substitutions)."""
    r = ONE
    for d in range(1, 5):
        r = mul(r, tau(x, d))
    n = -mul(r, x)[0]
    assert n in (1, -1), "not a unit"
    return scal(n, r)


def emb(x):
    """floating point: the five real values, j = 1..5 (z -> exp(2 pi i j/11))."""
    return [sum(x[k - 1] * 2 * cos(2 * pi * j * k / P) for k in range(1, H + 1))
            for j in range(1, H + 1)]


def t(k):
    k = idx(k)
    if k == 0:
        return scal(2, ONE)
    v = [0] * H
    v[k - 1] = 1
    return tuple(v)


ETA = {
    2: t(1),
    3: add(ONE, t(2)),
    4: add(t(1), t(3)),
    5: add(add(ONE, t(2)), t(4)),
}
ETA_INV = {a: inv_unit(e) for a, e in ETA.items()}


def unit_from_exponents(e):
    """eta_2^e[0] * eta_3^e[1] * eta_4^e[2] * eta_5^e[3]  (integers, any sign)."""
    r = ONE
    for a, n in zip((2, 3, 4, 5), e):
        r = mul(r, power(ETA[a] if n >= 0 else ETA_INV[a], abs(n)))
    return r


def gram(a):
    """the 5x5 matrix G[i][j] = trace(a t_i t_j): the quadratic form y -> trace(a y^2).
    Entries of `a` may be Fractions."""
    return [[trace(mul(a, mul(t(i), t(j)))) for j in range(1, H + 1)] for i in range(1, H + 1)]


def is_positive_definite(G):
    """exact: Gaussian elimination without pivoting on a symmetric matrix of Fractions;
    all five pivots positive  <=>  the form is a sum of five squares with positive
    rational coefficients (in particular it is >= 0 everywhere)."""
    n = len(G)
    A = [[Fraction(v) for v in row] for row in G]
    for i in range(n):
        if A[i][i] <= 0:
            return False
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    return True


def totally_positive(a):
    """exact test that y -> trace(a y^2) is positive definite (i.e. all five real values of a are
    positive), with no reference to the real values."""
    return is_positive_definite(gram(a))


if __name__ == "__main__":
    # self-test
    assert mul(ONE, t(3)) == t(3)
    for a in ETA:
        assert norm(ETA[a]) in (1, -1)
        assert mul(ETA[a], ETA_INV[a]) == ONE
    x = (3, -1, 4, 1, -5)
    y = (2, 7, -1, 8, 2)
    ex, ey, exy = emb(x), emb(y), emb(mul(x, y))
    assert all(abs(a * b - c) < 1e-9 for a, b, c in zip(ex, ey, exy))
    assert abs(sum(v * v for v in ex) - T(x)) < 1e-9
    assert abs(sum(ex) - trace(x)) < 1e-9
    n = 1.0
    for v in ex:
        n *= v
    assert abs(n - norm(x)) < 1e-6
    assert totally_positive(mul(x, x)) and not totally_positive(x)
    print("eta_a:", ETA)
    print("norms:", {a: norm(e) for a, e in ETA.items()}, " T:", {a: T(e) for a, e in ETA.items()})
    print("self-test passed")
