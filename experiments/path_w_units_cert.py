"""Path W, units at 13: the exact certificate for "every unit is +-eta_2^a ... eta_6^e".

Basis e0..e5 = t1, t2, t4, t5, t3, t6 (conjugation = cyclic shift), as in
Fermat/Thirteen/Six/Basic.lean. Exact integer arithmetic throughout.

 1. The reducing units s_1..s_5 and the multiplier v found by the linear programme of
    path_w_units_lp.py, as sextuples; D_i(d) = T(s_i * sh^d(v)) - T(v).
 2. Integer weights k_i with  sum_i k_i D_i(d) <= -c0  for d = 1..5.  Then for all u, y:

        c0 T(u) T(y) + sum_i k_i sum_j [T(u sh^j(s_i)) - T(u)] T(sh^j(v) y)
                     + sum_{d=1..5} A_d T(u sh^d(y))  =  M T(u y),

    A_d = -c0 - sum_i k_i D_i(d) >= 0,  M = c0 + sum_i k_i D_i(0).
    A unit u that none of the 30 units sh^j(s_i) makes smaller has
    T(u) T(1/u) <= 6 M / c0.  The identity is checked on random integer points.
 3. All nonzero sextuples with T <= 35, with their norms; the units among them as words in
    eta_2..eta_6.

Run:  python3 experiments/path_w_units_cert.py [--table]
"""
import itertools
import random
import sys
from fractions import Fraction as F

P = 13
EXP = [1, 2, 4, 5, 3, 6]
IDX = {1: 0, 2: 1, 4: 2, 5: 3, 3: 4, 6: 5}


def fold(k):
    k %= P
    return min(k, P - k)


def mul(x, y):
    a = [0] * 7
    for i in range(6):
        for j in range(6):
            c = x[i] * y[j]
            if c:
                a[fold(EXP[i] + EXP[j])] += c
                a[fold(EXP[i] - EXP[j])] += c
    return tuple(a[EXP[i]] - 2 * a[0] for i in range(6))


def sh(x, d=1):
    for _ in range(d % 6):
        x = (x[5],) + tuple(x[:5])
    return x


def T(d):
    s = sum(d)
    return 13 * sum(a * a for a in d) - 2 * s * s


ONE = (-1,) * 6


def tk(*ks):
    v = [0] * 6
    for k in ks:
        v[IDX[k]] += 1
    return tuple(v)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


ETA = [tk(1), add(ONE, tk(2)), tk(1, 3), add(ONE, tk(2, 4)), tk(1, 3, 5)]   # eta_2 .. eta_6


def norm(x):
    p = x
    c = x
    for _ in range(5):
        c = sh(c)
        p = mul(p, c)
    assert len(set(p)) == 1
    return -p[0]


def inverse(g):
    c, inv = g, ONE
    for _ in range(5):
        c = sh(c)
        inv = mul(inv, c)
    if mul(inv, g) != ONE:
        inv = tuple(-a for a in inv)
    assert mul(inv, g) == ONE
    return inv


ETAINV = [inverse(g) for g in ETA]


def power(e):
    u = ONE
    for a, k in enumerate(e):
        g = ETA[a] if k >= 0 else ETAINV[a]
        for _ in range(abs(k)):
            u = mul(u, g)
    return u


def main():
    random.seed(13)
    s_exp = [(-1, 0, -1, 1, 0), (-1, 0, 0, 0, 0), (-1, 0, 0, 1, -1), (-1, 1, 0, 0, -1),
             (-1, 1, 0, 0, 0)]
    v_exp = (-2, 1, -1, 0, -1)
    S = [power(e) for e in s_exp]
    v = power(v_exp)
    print("multiplier v =", v, " T =", T(v), " = eta^", v_exp)
    D = []
    for s, e in zip(S, s_exp):
        d = [T(mul(s, sh(v, k))) - T(v) for k in range(6)]
        D.append(d)
        print("s =", s, " T =", T(s), " = eta^", e, " D =", d)
    # weights from the linear programme (floating point), made integral
    kf = [0.000847451, 0.000954194, 7.01161e-05, 9.38712e-05, 0.00095366]
    best = None
    for lam in range(1000, 400000, 1000):
        for bump in (0, 1):
            k = [int(round(lam * x)) + bump for x in kf]
            worst = max(sum(k[i] * D[i][d] for i in range(5)) for d in range(1, 6))
            if worst >= 0:
                continue
            c0 = -worst
            M = c0 + sum(k[i] * D[i][0] for i in range(5))
            bound = F(6 * M, c0)
            if best is None or bound < best[0]:
                best = (bound, k, c0, M)
    bound, k, c0, M = best
    A = [0] + [-c0 - sum(k[i] * D[i][d] for i in range(5)) for d in range(1, 6)]
    print(f"weights k = {k}, c0 = {c0}, M = {M}, A = {A}")
    print(f"bound: T(u) T(1/u) <= 6M/c0 = {float(bound):.3f}  (36^2 = 1296)")
    assert all(a >= 0 for a in A) and bound < 1296
    for _ in range(300):
        u = tuple(random.randint(-6, 6) for _ in range(6))
        y = tuple(random.randint(-6, 6) for _ in range(6))
        lhs = c0 * T(u) * T(y)
        for i in range(5):
            for j in range(6):
                lhs += k[i] * (T(mul(u, sh(S[i], j))) - T(u)) * T(mul(sh(v, j), y))
        for d in range(1, 6):
            lhs += A[d] * T(mul(u, sh(y, d)))
        assert lhs == M * T(mul(u, y))
    print("identity checked on 300 random pairs")
    # the list
    pts = [x for x in itertools.product(range(-5, 6), repeat=6) if any(x) and T(x) <= 35]
    units = [x for x in pts if norm(x) in (1, -1)]
    print(f"{len(pts)} nonzero sextuples with T <= 35; {len(units)} units; "
          f"norms of the others: {sorted(set(abs(norm(x)) for x in pts if x not in units))}")
    print("largest |component|:", max(max(abs(a) for a in x) for x in pts),
          " largest |difference|:", max(max(x) - min(x) for x in pts))
    # express the units as words in eta_2..eta_6 and their inverses (breadth first)
    words = {ONE: (0,) * 5}
    frontier = [ONE]
    need = set(units)

    def reached(x):
        return x in words or tuple(-c for c in x) in words

    depth = 0
    while not all(reached(x) for x in need):
        depth += 1
        new = []
        for u in frontier:
            for a in range(5):
                for g, sgn in ((ETA[a], 1), (ETAINV[a], -1)):
                    w = mul(u, g)
                    if reached(w):
                        continue
                    e = list(words[u])
                    e[a] += sgn
                    words[w] = tuple(e)
                    new.append(w)
        frontier = new
    print(f"every unit with T <= 35 is +- a word of length <= {depth}")
    table = []
    for x in units:
        if x in words:
            table.append((x, 1, words[x]))
        else:
            table.append((x, -1, words[tuple(-c for c in x)]))
    assert all(tuple(sg * c for c in power(e)) == x for x, sg, e in table)
    print("largest exponent in absolute value:", max(max(abs(a) for a in e) for _, _, e in table))
    # the 30 reducing units sh^j(s_i) as words
    red = [(i, j, sh(S[i], j)) for i in range(5) for j in range(6)]
    while not all(reached(x) for _, _, x in red):
        depth += 1
        new = []
        for u in frontier:
            for a in range(5):
                for g, sgn in ((ETA[a], 1), (ETAINV[a], -1)):
                    w = mul(u, g)
                    if reached(w):
                        continue
                    e = list(words[u])
                    e[a] += sgn
                    words[w] = tuple(e)
                    new.append(w)
        frontier = new
    redtab = []
    for i, j, x in red:
        if x in words:
            redtab.append((i, j, x, 1, words[x]))
        else:
            redtab.append((i, j, x, -1, words[tuple(-c for c in x)]))
    assert all(tuple(sg * c for c in power(e)) == x for _, _, x, sg, e in redtab)
    print(f"the 30 reducing units are +- words of length <= {depth}")
    if "--table" in sys.argv:
        print("REDUCING  i j  x (6)  sign  exponents (5)")
        for i, j, x, sg, e in redtab:
            print(i, j, " ".join(map(str, x)), sg, " ".join(map(str, e)))
        print("MULTIPLIER", " ".join(map(str, v)))
        print("WEIGHTS k", k, "c0", c0, "M", M, "A", A)
        print("TABLE  x (6)  sign  exponents of eta_2..eta_6 (5)")
        for x, sg, e in table:
            print(" ".join(map(str, x)), sg, " ".join(map(str, e)))
        print("ETA", ETA)
        print("ETAINV", ETAINV)


if __name__ == "__main__":
    main()
