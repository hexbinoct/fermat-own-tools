"""Path U: the three-component numbers at 7, built from whole numbers.

The real numbers built from a 7th root of unity z are the whole-number combinations of
t1 = z + 1/z, t2 = z^2 + 1/z^2, t3 = z^3 + 1/z^3  (t1 + t2 + t3 = -1). A number is a triple
(a, b, c) = a*t1 + b*t2 + c*t3. The conjugation z -> z^2 is the cyclic shift (a, b, c) -> (c, a, b).
T(x) = sum of the squares of the three real values = 5(a^2+b^2+c^2) - 4(ab+bc+ca).

This script prepares what a proof from whole numbers needs (Q4 / Q23 in QUEUE.md):

 1. division with remainder: a subdivision of the unit cube into k^3 cells and, for each cell,
    a lattice point q such that T(t - q) < 3 at all eight corners (T is convex, so then on the
    whole cell); T < 3 gives |norm| < 1 by the inequality of the means;
 2. all units: a reducing unit s and a multiplier unit v with
        D(d) = T(s * shift^d(v)) - T(v) < 0  for d = 1, 2,
    which gives an identity  C*T(uy) = c0*T(u)T(y) + sum_j [T(u s^(j)) - T(u)] T(v^(j) y) + ...
    and bounds T(u)*T(1/u) for a unit u that s and its conjugates cannot make smaller;
 3. the list of triples with small T.

Everything is exact integer or rational arithmetic.
"""
from fractions import Fraction as F
from itertools import product

# multiplication table on (t1, t2, t3): t_i t_j = t_(i+j) + t_(i-j), t_0 = 2 = -2(t1+t2+t3)
SQ = {0: (-2, -1, -2), 1: (-2, -2, -1), 2: (-1, -2, -2)}      # t1^2, t2^2, t3^2
CR = {(0, 1): (1, 0, 1), (0, 2): (0, 1, 1), (1, 2): (1, 1, 0)}  # t1 t2, t1 t3, t2 t3


def mul(x, y):
    r = [0, 0, 0]
    for i in range(3):
        for j in range(3):
            c = x[i] * y[j]
            if c == 0:
                continue
            v = SQ[i] if i == j else CR[(min(i, j), max(i, j))]
            for k in range(3):
                r[k] += c * v[k]
    return tuple(r)


def shift(x, d=1):
    for _ in range(d % 3):
        x = (x[2], x[0], x[1])
    return x


def T(x):
    a, b, c = x
    return 5 * (a * a + b * b + c * c) - 4 * (a * b + b * c + c * a)


def norm(x):
    y = mul(mul(x, shift(x)), shift(x, 2))      # an integer times 1 = (-n, -n, -n)
    assert y[0] == y[1] == y[2]
    return -y[0]


ONE = (-1, -1, -1)
T1, T2, T3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
assert mul(T1, mul(T2, T3)) == ONE and norm(T1) == 1 and T(ONE) == 3


def inv(u):
    n = norm(u)
    assert n in (1, -1)
    w = mul(shift(u), shift(u, 2))
    return tuple(n * t for t in w)


def cells(k):
    """For each cell of side 1/k: a lattice point with T < 3 at the eight corners."""
    out, worst = {}, 0
    for j in product(range(k), repeat=3):
        best = None
        for q in product(range(-1, 3), repeat=3):
            m = max(T(tuple(F(j[i] + e[i], k) - q[i] for i in range(3)))
                    for e in product((0, 1), repeat=3))
            if best is None or m < best[0]:
                best = (m, q)
        out[j] = best
        worst = max(worst, best[0])
    return out, worst


def main():
    print("1. division with remainder")
    for k in (2, 3, 4, 5, 6):
        out, worst = cells(k)
        print(f"   cells of side 1/{k}: worst corner value {worst} = {float(worst):.4f}"
              f"  ({'works' if worst < 3 else 'fails'})")
    print("2. units with small T")
    units = {}
    for a in range(-6, 7):
        for b in range(-6, 7):
            u = ONE
            for _ in range(abs(a)):
                u = mul(u, T1 if a > 0 else inv(T1))
            for _ in range(abs(b)):
                u = mul(u, T2 if b > 0 else inv(T2))
            units[u] = (a, b)
    small = sorted((T(u), u, e) for u, e in units.items() if T(u) <= 40)
    for t, u, e in small[:14]:
        print(f"   T = {t:3d}  {u}  = t1^{e[0]} t2^{e[1]}")
    print("3. pairs (s, v) with D(1) < 0 and D(2) < 0, D(d) = T(s * shift^d v) - T(v)")
    cand = [u for u in units if T(u) <= 60]
    found = []
    for s in cand:
        if s in (ONE, tuple(-t for t in ONE)):
            continue
        for v in cand:
            D = [T(mul(s, shift(v, d))) - T(v) for d in range(3)]
            if D[1] < 0 and D[2] < 0:
                found.append((T(s), T(v), s, v, D))
    found.sort()
    for row in found[:8]:
        print("  ", row)
    print("4. triples with T <= bound")
    for bound in (10, 20, 30):
        L = [x for x in product(range(-6, 7), repeat=3) if x != (0, 0, 0) and T(x) <= bound]
        nu = sum(1 for x in L if norm(x) in (1, -1))
        inC = sum(1 for x in L if x in units or tuple(-t for t in x) in units)
        print(f"   T <= {bound}: {len(L)} triples, {nu} units, {inC} of them +-t1^a t2^b")


if __name__ == "__main__":
    main()


def checks():
    """Exact checks of the statements the Lean proof will use."""
    import random
    random.seed(1)
    s = (0, 1, 1)
    # identity: T(u)T(y) + sum_j [T(u s^(j)) - T(u)] T(s^(j) y) = 21 T(u y)
    for _ in range(2000):
        u = tuple(random.randint(-9, 9) for _ in range(3))
        y = tuple(random.randint(-9, 9) for _ in range(3))
        lhs = T(u) * T(y) + sum((T(mul(u, shift(s, j))) - T(u)) * T(mul(shift(s, j), y))
                                for j in range(3))
        assert lhs == 21 * T(mul(u, y)), (u, y)
    print("5. identity  T(u)T(y) + sum_j [T(u s_j) - T(u)] T(s_j y) = 21 T(uy)  holds"
          " (2000 random pairs), s_j the shifts of (0, 1, 1)")
    # consequence: reduced unit has T(u) T(1/u) <= 63, so T <= 7 for u or 1/u
    L = [x for x in product(range(-3, 4), repeat=3) if x != (0, 0, 0) and T(x) <= 7]
    print("   triples with T <= 7:", len(L), sorted(set(T(x) for x in L)),
          "all units:", all(norm(x) in (1, -1) for x in L))
    # the inequality of the means: T^3 - 27 N^2 >= 0, and N even only for even triples
    for x in product(range(-6, 7), repeat=3):
        assert T(x) ** 3 >= 27 * norm(x) ** 2
    assert all(norm(x) % 2 == 1 for x in product(range(2), repeat=3) if x != (0, 0, 0))
    print("6. T^3 >= 27 N^2 on a box; the norm is odd unless all components are even")
    # 7th powers: t_i^7 = 2 mod 7; t1^r t2^s is a whole number mod 7 only for r = s = 0
    def pw(x, n):
        r = ONE
        for _ in range(n):
            r = mul(r, x)
        return r
    for t in (T1, T2, T3):
        d = tuple(a - b for a, b in zip(pw(t, 7), (-2, -2, -2)))
        assert all(c % 7 == 0 for c in d)
    bad = []
    for r in range(7):
        for e in range(7):
            x = mul(pw(T1, r), pw(T2, e))
            if (x[0] - x[1]) % 7 == 0 and (x[1] - x[2]) % 7 == 0:
                bad.append((r, e))
    print("7. t_i^7 = 2 mod 7;  t1^r t2^s is a whole number mod 7 exactly for (r, s) in", bad)
    # mu = 2 - t1 and its relatives
    mu = tuple(a - b for a, b in zip((-2, -2, -2), T1))
    print("8. mu = 2 - t1 =", mu, " norm", norm(mu), " mu^3 / 7 =",
          tuple(F(c, 7) for c in pw(mu, 3)), " norm of that", norm(tuple(c // 7 for c in pw(mu, 3))))
    cs = [tuple(a - b for a, b in zip((-2, -2, -2), t)) for t in (T1, T2, T3)]
    def divide(x, y):
        n = norm(y)
        w = mul(x, mul(shift(y), shift(y, 2)))
        assert all(c % n == 0 for c in w), (x, y)
        return tuple(c // n for c in w)
    for j in (1, 2):
        q = divide(cs[j], mu)
        print(f"   c_{j+1} / mu = {q}  norm {norm(q)}")
    for i in range(3):
        for j in range(i + 1, 3):
            d = tuple(a - b for a, b in zip(cs[i], cs[j]))
            q = divide(d, mu)
            print(f"   (c_{i+1} - c_{j+1}) / mu = {q}  norm {norm(q)}")
    e1 = tuple(sum(c[k] for c in cs) for k in range(3))
    e2 = tuple(a + b + c for a, b, c in zip(mul(cs[0], cs[1]), mul(cs[0], cs[2]), mul(cs[1], cs[2])))
    e3 = mul(cs[0], mul(cs[1], cs[2]))
    print("   symmetric functions of the c_j:", e1, e2, e3, "(7, 14, 7 times (-1,-1,-1))")


if __name__ == "__main__":
    checks()
