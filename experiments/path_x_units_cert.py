"""Path X, units at 17: the exact certificate for "every unit is +-eta_2^a ... eta_8^g".

General version of experiments/path_w_units_cert.py (p = 13); the arithmetic is in
path_x_real.py. Exact integer arithmetic, except where marked.

 1. Reducing units s_1..s_7 and one multiplier v, found by the linear programme of
    path_x_units_lp.py on the pool of exponents -2..2 (floating point, a search).
    D_i(d) = T(s_i * sh^d(v)) - T(v), exact.
 2. Integer weights k_i with  sum_i k_i D_i(d) <= -c0  for d = 1..7.  Then for all u, y:

        c0 T(u) T(y) + sum_i k_i sum_j [T(u sh^j(s_i)) - T(u)] T(sh^j(v) y)
                     + sum_{d=1..7} A_d T(u sh^d(y))  =  M T(u y),

    A_d = -c0 - sum_i k_i D_i(d) >= 0,  M = c0 + sum_i k_i D_i(0).
    A unit u that none of the 56 units sh^j(s_i) makes smaller has
    T(u) T(1/u) <= 8 M / c0 < 137^2, so T <= 136 for u or for 1/u.
    The identity is checked on random integer points.
 3. All nonzero numbers with T <= 136 (70,066 of them), with their norms; the units among
    them (5,906) as words in eta_2..eta_8. Up to sign and conjugation: the representatives
    with x0 = max |x_i| (the "canonical" ones; the Lean proof enumerates exactly these).

Run:  python3 experiments/path_x_units_cert.py [--table]
"""
import math
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from path_x_real import Real

P = 17
R = Real(P)
N = R.n
ETA = [R.eta(k) for k in range(2, N + 1)]
ETAINV = [R.inverse(g) for g in ETA]

# from the linear programme (experiments/path_x_units_lp.py and its variants with one
# multiplier): exponents of eta_2..eta_8
S_EXP = [(-1, 1, 1, 1, 0, -1, -1), (0, 0, 1, 0, 0, 0, -1), (0, 0, 1, 1, 0, -1, -1),
         (0, 1, 1, 0, 0, -1, -1), (0, 1, 1, 0, 0, 0, -2), (0, 1, 1, 1, -1, -1, -2),
         (0, 1, 1, 1, 0, -1, -1)]
V_EXP = (1, -1, 0, -1, 2, 2, 2)
RBOUND = 136


def power(e):
    u = R.ONE
    for a, k in enumerate(e):
        g = ETA[a] if k >= 0 else ETAINV[a]
        for _ in range(abs(k)):
            u = R.mul(u, g)
    return u


def enumerate_small(r):
    """All x with T(x) <= r. With k components fixed (sum s, sum of squares q) and m left,
    the least value of T over real completions is p q - 2 p s^2 / (p - 2m)."""
    p, n = P, N
    out = []
    B = math.isqrt(3 * r // p)

    def rec(k, xs, s, q):
        m = n - k
        if p * q * (p - 2 * m) - 2 * p * s * s > r * (p - 2 * m):
            return
        if k == n:
            out.append(tuple(xs))
            return
        for a in range(-B, B + 1):
            xs.append(a)
            rec(k + 1, xs, s + a, q + a * a)
            xs.pop()

    rec(0, [], 0, 0)
    return out


def is_canonical(x):
    return x[0] >= 0 and all(abs(a) <= x[0] for a in x)


def solve_word(x, le_pinv, le):
    """Exponents e with x = +-eta^e, from the logarithms (floating point), checked exactly."""
    import numpy as np
    lv = np.log(np.abs(np.array(R.emb(x))))
    e = tuple(int(v) for v in np.rint(lv @ le_pinv))
    w = power(e)
    if w == x:
        return 1, e
    if tuple(-a for a in w) == x:
        return -1, e
    raise AssertionError((x, e))


def certificate(verbose=True):
    """Compute everything; returns the data as a dictionary (used by tools/gen_eight_units.py)."""
    import numpy as np
    print_ = print if verbose else (lambda *a, **k: None)
    random.seed(17)
    S0 = [power(e) for e in S_EXP]
    v0 = power(V_EXP)
    # rotate v so that its largest conjugate is the first one, and each s so that its
    # largest conjugate is the first one (the programme found them in that position)
    def rot_peak(x):
        em = np.abs(np.array(R.emb(x)))
        best = None
        for d in range(N):
            y = R.sh(x, d)
            if np.argmax(np.abs(np.array(R.emb(y)))) == 0:
                best = (d, y)
        return best
    dv, v = rot_peak(v0)
    print_("multiplier v = sh^%d(eta^%s) =" % (dv, V_EXP), v, " T =", R.T(v))
    # candidates: all conjugates of the seven units; the exact numbers D(d)
    cands = []
    for e, s in zip(S_EXP, S0):
        for d in range(N):
            sd = R.sh(s, d)
            D = [R.T(R.mul(sd, R.sh(v, k))) - R.T(v) for k in range(N)]
            cands.append((e, d, sd, D))
    # check the generic identity on one candidate
    e, d, s, D = cands[3]
    for _ in range(20):
        u = tuple(random.randint(-5, 5) for _ in range(N))
        y = tuple(random.randint(-5, 5) for _ in range(N))
        lhs = sum((R.T(R.mul(u, R.sh(s, j))) - R.T(u)) * R.T(R.mul(R.sh(v, j), y)) for j in range(N))
        rhs = sum(D[k] * R.T(R.mul(u, R.sh(y, k))) for k in range(N))
        assert lhs == rhs
    # the linear programme on these candidates (floating point)
    from scipy.optimize import linprog
    A = np.array([c[3] for c in cands], dtype=float).T / R.T(v)        # N x 56
    res = linprog(A[0], A_ub=A[1:], b_ub=-np.ones(N - 1), bounds=[(0, None)] * A.shape[1], method="highs")
    assert res.success
    act = [i for i in range(len(cands)) if res.x[i] > 1e-12]
    print_("programme: bound %.2f with %d reducing units" % (N * (1 + res.fun), len(act)))
    S = [cands[i][2] for i in act]
    Dm = [cands[i][3] for i in act]
    kf = [res.x[i] for i in act]
    for i in act:
        print_("  s = sh^%d(eta^%s) = %s  T = %d  D = %s" % (cands[i][1], cands[i][0], cands[i][2], R.T(cands[i][2]), cands[i][3]))
    best = None
    for lam in [10 ** a * b for a in range(3, 9) for b in (1, 2, 5)]:
        for bump in (0, 1):
            k = [int(round(lam * x)) + bump for x in kf]
            g = 0
            for a in k:
                g = math.gcd(g, a)
            worst = max(sum(k[i] * Dm[i][d] for i in range(len(k))) for d in range(1, N))
            if worst >= 0:
                continue
            c0 = -worst
            M = c0 + sum(k[i] * Dm[i][0] for i in range(len(k)))
            bound = F(N * M, c0)
            if bound < (RBOUND + 1) ** 2 and (best is None or M < best[3]):
                best = (bound, k, c0, M)
    bound, k, c0, M = best
    A_ = [0] + [-c0 - sum(k[i] * Dm[i][d] for i in range(len(k))) for d in range(1, N)]
    print_(f"weights k = {k}, c0 = {c0}, M = {M}, A = {A_}")
    print_(f"bound: T(u) T(1/u) <= {N}M/c0 = {float(bound):.3f}  ({RBOUND + 1}^2 = {(RBOUND + 1) ** 2}); floor = {N * M // c0}")
    assert all(a >= 0 for a in A_) and bound < (RBOUND + 1) ** 2
    for _ in range(50):
        u = tuple(random.randint(-6, 6) for _ in range(N))
        y = tuple(random.randint(-6, 6) for _ in range(N))
        lhs = c0 * R.T(u) * R.T(y)
        for i in range(len(k)):
            for j in range(N):
                lhs += k[i] * (R.T(R.mul(u, R.sh(S[i], j))) - R.T(u)) * R.T(R.mul(R.sh(v, j), y))
        for d in range(1, N):
            lhs += A_[d] * R.T(R.mul(u, R.sh(y, d)))
        assert lhs == M * R.T(R.mul(u, y))
    print_("identity checked on 50 random pairs")
    # the list
    pts = [x for x in enumerate_small(RBOUND) if any(x)]
    norms = {x: R.norm(x) for x in pts}
    units = [x for x in pts if norms[x] in (1, -1)]
    print_(f"{len(pts)} nonzero numbers with T <= {RBOUND}; {len(units)} units; largest |component| "
          f"{max(max(abs(a) for a in x) for x in pts)}")
    others = sorted(set(abs(norms[x]) for x in pts if x not in set(units)))
    print_(f"norms of the others: {len(others)} values from {others[0]} to {others[-1]}; the first: {others[:12]}")
    can = [x for x in pts if is_canonical(x)]
    canu = [x for x in can if norms[x] in (1, -1)]
    print_(f"canonical (x0 = max |x_i|): {len(can)} numbers, {len(canu)} units")
    le = np.array([np.log(np.abs(R.emb(g))) for g in ETA])        # 7 x 8
    le_pinv = np.linalg.pinv(le)                                   # 8 x 7
    table = []
    for x in canu:
        sg, e = solve_word(x, le_pinv, le)
        table.append((x, sg, e))
    print_("largest exponent in the table of canonical units:", max(max(abs(a) for a in e) for _, _, e in table))
    red = []
    for i, s in enumerate(S):
        for j in range(N):
            x = R.sh(s, j)
            sg, e = solve_word(x, le_pinv, le)
            red.append((i, j, x, sg, e))
    print_("largest exponent among the 56 reducing units:", max(max(abs(a) for a in e) for *_, e in red))
    # the conjugates of the eta_k as words (the Lean proof moves a word along the conjugation)
    shw = []
    for a, g in enumerate(ETA):
        sg, e = solve_word(R.sh(g), le_pinv, le)
        shw.append((a + 2, sg, e))
        print_(f"  sh(eta_{a + 2}) = {'+' if sg > 0 else '-'} eta^{e}")
    return dict(S=S, D=Dm, v=v, k=k, c0=c0, M=M, A=A_, table=table, red=red, shift=shw, can=can,
                norms=norms)


def main():
    d = certificate()
    S, Dm, v, k, c0, M, A_ = d["S"], d["D"], d["v"], d["k"], d["c0"], d["M"], d["A"]
    table, red, shw, can, norms = d["table"], d["red"], d["shift"], d["can"], d["norms"]
    if "--table" in sys.argv:
        print("ETA", ETA)
        print("ETAINV", ETAINV)
        print("MULTIPLIER", " ".join(map(str, v)))
        print("WEIGHTS k", k, "c0", c0, "M", M, "A", A_)
        print("REDUCING  i j  x (8)  sign  exponents (7)  D (8, only for j = 0)")
        for i, j, x, sg, e in red:
            print(i, j, " ".join(map(str, x)), sg, " ".join(map(str, e)), " ".join(map(str, Dm[i])) if j == 0 else "")
        print("SHIFT  k  sign  exponents (7)   meaning sh(eta_k) = sign * eta^exponents")
        for a, sg, e in shw:
            print(a, sg, " ".join(map(str, e)))
        print("TABLE  x (8)  sign  exponents of eta_2..eta_8 (7)")
        for x, sg, e in table:
            print(" ".join(map(str, x)), sg, " ".join(map(str, e)))
        print("NONUNITS  x (8)  norm")
        for x in can:
            if norms[x] not in (1, -1):
                print(" ".join(map(str, x)), norms[x])


if __name__ == "__main__":
    main()
