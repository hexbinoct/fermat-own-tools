"""Path W, the unit lemma at 13 by a truncated logarithm.

Six-component numbers at 13 (basis e0..e5 = t1, t2, t4, t5, t3, t6). mu = 2 - t1 has norm 13
and mu^6 = 13 * unit. For x divisible by mu put

    L(x) = 60x - 30x^2 + 20x^3 - 15x^4 + 12x^5        (60 times the logarithm series cut at 5).

 1. L(x + y + xy) - L(x) - L(y) is a polynomial all of whose terms have total degree >= 6
    (printed below with its coefficients). So for x, y divisible by mu it is divisible by
    mu^6, that is by 13: w -> L(w - 1) turns products of numbers congruent to 1 modulo mu
    into sums, modulo 13.
 2. For the five units eta_2..eta_6: V_a = L(eta_a^12 - 1) modulo 13, and a 5 x 5 minor of
    the matrix (V_a) that is invertible modulo 13, with its inverse. Hence
    sum_a r_a V_a = 0 (mod 13) only if every r_a is divisible by 13.
 3. Consequence (proved in Lean, not here): a unit +-prod eta_a^(e_a) that is congruent to a
    whole number modulo 13 has all e_a divisible by 13, so it is a 13th power.
 4. The data for the descent: mu, mu^6/13, c_j = 2 - t_j, the quotients c_j/mu and
    (c_i - c_j)/mu (all units), and the symmetric functions of the c_j.

Exact integer arithmetic. Run:  python3 experiments/path_w_log.py
"""
from fractions import Fraction as F
from itertools import combinations

from path_w_units_cert import ETA, ONE, T, add, inverse, mul, norm, sh, tk

P = 13


def poly_mul(a, b):
    r = {}
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            r[(i + k, j + l)] = r.get((i + k, j + l), 0) + c * d
    return {m: c for m, c in r.items() if c}


def poly_add(a, b, s=1):
    r = dict(a)
    for m, c in b.items():
        r[m] = r.get(m, 0) + s * c
    return {m: c for m, c in r.items() if c}


COEF = [60, -30, 20, -15, 12]


def Lpoly(z):
    r, pw = {}, {(0, 0): 1}
    for c in COEF:
        pw = poly_mul(pw, z)
        r = poly_add(r, {m: c * v for m, v in pw.items()})
    return r


def scal(n, x):
    return tuple(n * a for a in x)


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def Lval(x):
    r, pw = (0,) * 6, ONE
    for c in COEF:
        pw = mul(pw, x)
        r = add(r, scal(c, pw))
    return r


def power(x, n):
    r = ONE
    for _ in range(n):
        r = mul(r, x)
    return r


def divide(x, y):
    n = norm(y)
    c, adj = y, ONE
    for _ in range(5):
        c = sh(c)
        adj = mul(adj, c)
    w = mul(x, adj)
    assert all(a % n == 0 for a in w), (x, y)
    return tuple(a // n for a in w)


def inv_mod_matrix(Mx, p):
    n = len(Mx)
    A = [[Mx[i][j] % p for j in range(n)] + [int(i == j) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] % p), None)
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        inv = pow(A[c][c], p - 2, p)
        A[c] = [a * inv % p for a in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(a - f * b) % p for a, b in zip(A[r], A[c])]
    return [row[n:] for row in A]


def main():
    x, y = {(1, 0): 1}, {(0, 1): 1}
    R = poly_add(poly_add(Lpoly(poly_add(poly_add(x, y), poly_mul(x, y))), Lpoly(x), -1), Lpoly(y), -1)
    print("1. L(x + y + xy) - L(x) - L(y): lowest total degree", min(i + j for i, j in R),
          ", terms:", len(R))
    print("   ", " + ".join(f"({c})*x^{i}*y^{j}" for (i, j), c in sorted(R.items())))
    mu = sub(scal(2, ONE), tk(1))
    print("4. mu = 2 - t1 =", mu, " norm", norm(mu), " mu^6 / 13 =", divide(power(mu, 6), scal(13, ONE)),
          " (norm", norm(divide(power(mu, 6), scal(13, ONE))), ")")
    print("2. V_a = L(eta_a^12 - 1) modulo 13")
    V = []
    for a, g in enumerate(ETA):
        w = power(g, 12)
        z = sub(w, ONE)
        q = divide(z, mu)             # eta^12 = 1 modulo mu
        v = tuple(c % P for c in Lval(z))
        V.append(v)
        print(f"   eta_{a + 2}^12 - 1 = mu * (...)  ok;  V = {v}")
    for cols in combinations(range(6), 5):
        Mx = [[V[a][c] for c in cols] for a in range(5)]
        inv = inv_mod_matrix(Mx, P)
        if inv is not None:
            print("   columns", cols, "give an invertible 5 x 5 matrix modulo 13; inverse:")
            for row in inv:
                print("     ", row)
            break
    else:
        print("   NO invertible minor: the method fails")
    # test of the additivity on random multiples of mu
    import random
    random.seed(5)
    for _ in range(200):
        a = mul(mu, tuple(random.randint(-9, 9) for _ in range(6)))
        b = mul(mu, tuple(random.randint(-9, 9) for _ in range(6)))
        d = sub(sub(Lval(add(add(a, b), mul(a, b))), Lval(a)), Lval(b))
        assert all(c % P == 0 for c in d)
    print("   additivity modulo 13 checked on 200 random pairs of multiples of mu")
    print("4. the numbers c_j = 2 - t_j, j = 1..6 (in the order t1, t2, t4, t5, t3, t6)")
    order = [1, 2, 4, 5, 3, 6]
    c = [sub(scal(2, ONE), tk(k)) for k in order]
    for k, cj in zip(order, c):
        q = divide(cj, mu)
        print(f"   c(t{k}) = {cj} = mu * {q}   (norm {norm(q)})")
    for i in range(6):
        for j in range(i + 1, 6):
            q = divide(sub(c[i], c[j]), mu)
            print(f"   c(t{order[i]}) - c(t{order[j]}) = mu * {q}   (norm {norm(q)})")
    es = []
    for k in range(1, 7):
        tot = (0,) * 6
        for idx in combinations(range(6), k):
            p = ONE
            for i in idx:
                p = mul(p, c[i])
            tot = add(tot, p)
        assert len(set(tot)) == 1
        es.append(-tot[0])
    print("   elementary symmetric functions of the c_j:", es)


if __name__ == "__main__":
    main()
