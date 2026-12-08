"""Path W, units at 13: a reduction identity for the six-component numbers.

Same method as experiments/path_p_reduce.py (11, five components) and path_u_three.py (7).
For units s_i, v_i and weights k_i >= 0, with x^(j) the j-th conjugate (z -> z^(2^j)):

    sum_i k_i sum_j [T(u s_i^(j)) - T(u)] T(v_i^(j) y)  =  sum_d (sum_i k_i D_i(d)) T(u y^(d)),
    D_i(d) = T(s_i v_i^(d)) - T(v_i)         (the convention is tested numerically below)

and T(u) T(y) = sum_d T(u y^(d)). If sum_i k_i D_i(d) <= -1 for d = 1..5 then

    (1 + sum_i k_i D_i(0)) T(u y) = T(u) T(y) + sum_i k_i sum_j [...] T(v_i^(j) y) + (terms >= 0)

so a unit u that none of the s_i^(j) makes smaller has T(u) T(1/u) <= 6 (1 + sum_i k_i D_i(0)).
The linear programme minimises that bound. numpy/scipy are used for the programme only; the
identity found is then checked exactly on random integer points.

Run:  python3 experiments/path_w_units.py [depth]
"""
import itertools
import random
import sys
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

from path_w_six import ETA, N, ONE, T, mul, shift


def conj(x, j):
    for _ in range(j % 6):
        x = shift(x)
    return x


def inverse(g):
    inv = ONE
    c = g
    for _ in range(5):
        c = shift(c)
        inv = mul(inv, c)
    if mul(inv, g) != ONE:
        inv = [-x for x in inv]
    assert mul(inv, g) == ONE
    return inv


def words(depth):
    gens = [ETA[a] for a in range(2, 7)]
    steps = gens + [inverse(g) for g in gens]
    out = {tuple(ONE): ()}
    frontier = [(ONE, ())]
    for _ in range(depth):
        new = []
        for u, w in frontier:
            for gi, g in enumerate(steps):
                x = mul(u, g)
                if tuple(x) in out or tuple(-c for c in x) in out:
                    continue
                out[tuple(x)] = w + (gi,)
                new.append((x, w + (gi,)))
        frontier = new
    return out


def D(s, v):
    return [T(mul(s, conj(v, d))) - T(v) for d in range(6)]


def lhs(u, y, s, v):
    return sum((T(mul(u, conj(s, j))) - T(u)) * T(mul(conj(v, j), y)) for j in range(6))


def main():
    depth = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    random.seed(13)
    U = words(depth)
    units = [list(u) for u in U]
    print(f"{len(units)} units up to sign; smallest T: {sorted(set(T(u) for u in units))[:8]}")
    # the convention for D
    s, v = units[3], units[7]
    for _ in range(20):
        u = [random.randint(-5, 5) for _ in range(N)]
        y = [random.randint(-5, 5) for _ in range(N)]
        d = D(s, v)
        assert lhs(u, y, s, v) == sum(d[k] * T(mul(u, conj(y, k))) for k in range(6))
        assert T(u) * T(y) == sum(T(mul(u, conj(y, k))) for k in range(6))
    print("convention for D checked on random points")
    # candidates: one representative s per conjugacy class is enough (the sum runs over j)
    cand = []
    small_s = [u for u in units if T(u) <= 40 and u != ONE]
    small_v = [u for u in units if T(u) <= 400]
    for s in small_s:
        for v in small_v:
            d = D(s, v)
            if min(d[1:]) < 0:
                cand.append((s, v, d))
    print(f"{len(cand)} candidate pairs (s with T <= 40, v with T <= 400)")
    single = [c for c in cand if max(c[2][1:]) < 0]
    print(f"{len(single)} single pairs with D(d) < 0 for all d = 1..5")
    A = np.array([c[2][1:] for c in cand], dtype=float).T          # 5 x n
    c0 = np.array([c[2][0] for c in cand], dtype=float)
    res = linprog(c0, A_ub=A, b_ub=-np.ones(5), bounds=[(0, None)] * len(cand), method="highs")
    if not res.success:
        print("the linear programme is infeasible with these candidates:", res.message)
        return
    k = res.x
    used = [(k[i], cand[i]) for i in range(len(cand)) if k[i] > 1e-9]
    bound = 6 * (1 + res.fun)
    print(f"optimum: T(u) T(1/u) <= {bound:.2f}  (so T <= {int(bound ** 0.5)} for u or 1/u), "
          f"{len(used)} pairs used")
    for w, (s, v, d) in used:
        print(f"   k = {w:.6f}  s = {s} (T {T(s)})  v = {v} (T {T(v)})  D = {d}")


if __name__ == "__main__":
    main()
