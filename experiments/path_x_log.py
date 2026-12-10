"""Path X, the unit lemma at 17 by a truncated logarithm; data for the descent.

General version of experiments/path_w_log.py (p = 13); the arithmetic is in path_x_real.py.
n = (p - 1)/2 components, mu = 2 - t1 has norm p and mu^n = p * unit. For x divisible by mu

    L(x) = sum_{k=1..n-1} (-1)^(k+1) (m/k) x^k,   m = lcm(1, ..., n-1)

(m times the logarithm series cut at n - 1; for 17: 420x - 210x^2 + 140x^3 - 105x^4 + 84x^5
- 70x^6 + 60x^7).

 1. L(x + y + xy) - L(x) - L(y) is a polynomial all of whose terms have total degree >= n.
    So for x, y divisible by mu it is divisible by mu^n, that is by p.
 2. For the units eta_2..eta_n: V_a = L(eta_a^(p-1) - 1) modulo p, and an (n-1) x (n-1) minor
    of the matrix (V_a) that is invertible modulo p, with its inverse.
 3. The data for the descent: mu, mu^n/p, c_j = 2 - t_j, the quotients c_j/mu and
    (c_i - c_j)/mu (all units), the symmetric functions of the c_j.
 4. The numbers (t_1 - t_c) for c != +-1 divide p (used for the residue fields).

Exact integer arithmetic. Run:  python3 experiments/path_x_log.py [p]
"""
import math
import random
import sys
from itertools import combinations

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from path_x_real import Real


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
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 17
    R = Real(p)
    n = R.n
    m = 1
    for k in range(1, n):
        m = m * k // math.gcd(m, k)
    COEF = [(-1) ** (k + 1) * (m // k) for k in range(1, n)]
    print(f"p = {p}, n = {n}, basis t_k for k = {R.EXP}; L has coefficients {COEF}")

    def Lpoly(z):
        r, pw = {}, {(0, 0): 1}
        for c in COEF:
            pw = poly_mul(pw, z)
            r = poly_add(r, {mm: c * v for mm, v in pw.items()})
        return r

    def Lval(x):
        r, pw = R.ZERO, R.ONE
        for c in COEF:
            pw = R.mul(pw, x)
            r = R.add(r, R.scal(c, pw))
        return r

    def divide(x, y):
        ok, q = R.divides(y, x)
        assert ok, (x, y)
        return q

    x, y = {(1, 0): 1}, {(0, 1): 1}
    D = poly_add(poly_add(Lpoly(poly_add(poly_add(x, y), poly_mul(x, y))), Lpoly(x), -1), Lpoly(y), -1)
    print("1. L(x + y + xy) - L(x) - L(y): lowest total degree", min(i + j for i, j in D), ", terms:", len(D))
    print("   ", " + ".join(f"({c})*x^{i}*y^{j}" for (i, j), c in sorted(D.items())))
    mu = R.sub(R.int(2), R.tk(1))
    eps = divide(R.pow(mu, n), R.int(p))
    print(f"3. mu = 2 - t1 = {mu}  norm {R.norm(mu)};  mu^{n} / {p} = {eps}  (norm {R.norm(eps)}), inverse {R.inverse(eps)}")
    print(f"2. V_a = L(eta_a^{p - 1} - 1) modulo {p}")
    V = []
    for a in range(2, n + 1):
        g = R.eta(a)
        w = R.pow(g, p - 1)
        z = R.sub(w, R.ONE)
        divide(z, mu)
        v = tuple(c % p for c in Lval(z))
        V.append(v)
        print(f"   eta_{a} = {g}, inverse {R.inverse(g)};  V = {v}")
    for cols in combinations(range(n), n - 1):
        Mx = [[V[a][c] for c in cols] for a in range(n - 1)]
        inv = inv_mod_matrix(Mx, p)
        if inv is not None:
            print(f"   columns {cols} give an invertible matrix modulo {p}; inverse (rows):")
            for row in inv:
                print("     ", row)
            # orientation: sum_a r_a V_a = 0 (mod p)  =>  r = 0, because (r . Mx) . inv = r
            for a in range(n - 1):
                for b in range(n - 1):
                    assert sum(Mx[a][c] * inv[c][b] for c in range(n - 1)) % p == int(a == b)
            break
    else:
        print("   NO invertible minor: the method fails")
    random.seed(5)
    for _ in range(100):
        a = R.mul(mu, tuple(random.randint(-9, 9) for _ in range(n)))
        b = R.mul(mu, tuple(random.randint(-9, 9) for _ in range(n)))
        d = R.sub(R.sub(Lval(R.add(R.add(a, b), R.mul(a, b))), Lval(a)), Lval(b))
        assert all(c % p == 0 for c in d)
    print(f"   additivity modulo {p} checked on 100 random pairs of multiples of mu")
    print(f"3. the numbers c_j = 2 - t_j in the order of the basis")
    c = [R.sub(R.int(2), R.tk(k)) for k in R.EXP]
    for k, cj in zip(R.EXP, c):
        q = divide(cj, mu)
        print(f"   c(t{k}) = {cj} = mu * {q}   (norm {R.norm(q)}, inverse {R.inverse(q)})")
    for i in range(n):
        for j in range(i + 1, n):
            q = divide(R.sub(c[i], c[j]), mu)
            print(f"   c(t{R.EXP[i]}) - c(t{R.EXP[j]}) = mu * {q}   (norm {R.norm(q)}, inverse {R.inverse(q)})")
    es = []
    for k in range(1, n + 1):
        tot = R.ZERO
        for idx in combinations(range(n), k):
            pr = R.ONE
            for i in idx:
                pr = R.mul(pr, c[i])
            tot = R.add(tot, pr)
        es.append(R.as_int(tot))
    print("   elementary symmetric functions of the c_j:", es)
    print(f"4. (t_1 - t_c) * w = {p}:")
    for cc in list(range(2, n + 1)) + [0]:
        d = R.sub(R.tk(1), R.tk(cc))
        w = divide(R.int(p), d)
        print(f"   c = {cc}: t_1 - t_c = {d}, w = {w}")


if __name__ == "__main__":
    main()
