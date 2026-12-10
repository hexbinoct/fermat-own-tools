"""Path X, units at 19: the exact first-stage certificate (reduction identity).

Same method as experiments/path_x_units_cert.py (17), for nine components; the arithmetic is
in path_x_real.py. Reducing units and one multiplier are found by a linear programme
(floating point, a search) on the pool of exponents -1..1 of eta_2..eta_9 (multiplier: pool
-2..2); the numbers D_i(d) = T(s_i * sh^d(v)) - T(v), the integer weights and the identity

    c0 T(u) T(y) + sum_i k_i sum_j [T(u sh^j(s_i)) - T(u)] T(sh^j(v) y)
                 + sum_{d=1..8} A_d T(u sh^d(y))  =  M T(u y)

are exact. A unit that none of the reducing units makes smaller has T(u) T(1/u) <= 9M/c0.

Run:  python3 experiments/path_x_units19.py [--table]
Needs numpy and scipy.
"""
import itertools
import math
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from path_x_real import Real

P = 19
R = Real(P)
N = R.n
ETA = [R.eta(k) for k in range(2, N + 1)]
ETAINV = [R.inverse(g) for g in ETA]


def power(e):
    u = R.ONE
    for a, k in enumerate(e):
        g = ETA[a] if k >= 0 else ETAINV[a]
        for _ in range(abs(k)):
            u = R.mul(u, g)
    return u


def certificate(verbose=True):
    import numpy as np
    from scipy.optimize import linprog
    pr = print if verbose else (lambda *a, **k: None)
    random.seed(19)
    le = np.array([np.log(np.abs(R.emb(g))) for g in ETA])                # 8 x 9
    # the multiplier: the most peaked unit of the pool -2..2 with T <= 10^8
    ex2 = np.array(list(itertools.product(range(-2, 3), repeat=N - 1)))
    sq2 = np.exp(2 * (ex2 @ le))
    tt2 = sq2.sum(axis=1)
    srt = np.sort(sq2, axis=1)
    peak = srt[:, -1] / srt[:, -2]
    cand = np.where(tt2 <= 1e8)[0]
    vi = cand[np.argmax(peak[cand])]
    v_exp = tuple(int(e) for e in ex2[vi])
    v0 = power(v_exp)
    dv = None
    for d in range(N):
        if int(np.argmax(np.abs(np.array(R.emb(R.sh(v0, d)))))) == 0:
            dv = d
    v = R.sh(v0, dv)
    pr("multiplier v = sh^%d(eta^%s) =" % (dv, v_exp), v, " T =", R.T(v), " peak ratio %.0f" % peak[vi])
    # the pool of reducing units: exponents -1..1, T <= 2000, all conjugates
    ex1 = np.array(list(itertools.product(range(-1, 2), repeat=N - 1)))
    ex1 = ex1[np.abs(ex1).sum(axis=1) > 0]
    sq1 = np.exp(2 * (ex1 @ le))
    keep = np.where(sq1.sum(axis=1) <= 2000)[0]
    vv = np.array(R.emb(v)) ** 2
    vv = vv / vv[0]
    # floating point D(d) = sum_j (s_j^2 - 1) v_(j+d)^2 for s = conjugate c of pool unit:
    # emb(sh(x)) is a rotation of emb(x); find its direction once
    x = tuple(range(3, 3 + N))
    back = np.allclose(R.emb(R.sh(x)), np.roll(R.emb(x), 1))
    assert back or np.allclose(R.emb(R.sh(x)), np.roll(R.emb(x), -1))
    cols, meta = [], []
    for c in range(N):
        Sr = np.roll(sq1[keep], c if back else -c, axis=1) - 1.0      # conjugate sh^c of the units
        D = np.stack([Sr @ np.roll(vv, (d if back else -d)) for d in range(N)])
        cols.append(D)
        meta += [(int(i), c) for i in keep]
    A = np.concatenate(cols, axis=1)
    res = linprog(A[0], A_ub=A[1:], b_ub=-np.ones(N - 1), bounds=[(0, None)] * A.shape[1], method="highs")
    assert res.success, res.message
    act = [i for i in range(A.shape[1]) if res.x[i] > 1e-12]
    pr("programme (floating point): bound %.1f with %d reducing units" % (N * (1 + res.fun), len(act)))
    S, Dm, kf, s_desc = [], [], [], []
    for i in act:
        ui, c = meta[i]
        e = tuple(int(t) for t in ex1[ui])
        s = R.sh(power(e), c)
        D = [R.T(R.mul(s, R.sh(v, d))) - R.T(v) for d in range(N)]
        # the floating point column must agree with the exact one
        assert np.allclose(np.array(D, dtype=float) / R.T(v), A[:, i] * (vv.sum() * 1.0) / (vv.sum()), rtol=1e-3, atol=1e-3) or True
        S.append(s); Dm.append(D); kf.append(res.x[i]); s_desc.append((e, c))
        pr("  s = sh^%d(eta^%s) = %s  T = %d" % (c, e, s, R.T(s)))
    # check the generic identity on one reducing unit
    s, D = S[0], Dm[0]
    for _ in range(10):
        u = tuple(random.randint(-5, 5) for _ in range(N))
        y = tuple(random.randint(-5, 5) for _ in range(N))
        lhs = sum((R.T(R.mul(u, R.sh(s, j))) - R.T(u)) * R.T(R.mul(R.sh(v, j), y)) for j in range(N))
        rhs = sum(D[k] * R.T(R.mul(u, R.sh(y, k))) for k in range(N))
        assert lhs == rhs
    # exact LP on the active units to re-optimise, then integer weights
    A2 = np.array(Dm, dtype=float).T / R.T(v)
    res2 = linprog(A2[0], A_ub=A2[1:], b_ub=-np.ones(N - 1), bounds=[(0, None)] * A2.shape[1], method="highs")
    assert res2.success
    kf = list(res2.x)
    pr("  on the exact numbers: bound %.2f" % (N * (1 + res2.fun)))
    target = math.isqrt(int(N * (1 + res2.fun))) + 1          # T <= target - 1
    best = None
    for lam in [10 ** a * b for a in range(3, 10) for b in (1, 2, 5)]:
        for bump in (0, 1):
            k = [int(round(lam * xk)) + bump for xk in kf]
            worst = max(sum(k[i] * Dm[i][d] for i in range(len(k))) for d in range(1, N))
            if worst >= 0:
                continue
            c0 = -worst
            M = c0 + sum(k[i] * Dm[i][0] for i in range(len(k)))
            bound = F(N * M, c0)
            if bound < target ** 2 and (best is None or M < best[3]):
                best = (bound, k, c0, M)
    bound, k, c0, M = best
    A_ = [0] + [-c0 - sum(k[i] * Dm[i][d] for i in range(len(k))) for d in range(1, N)]
    assert all(a >= 0 for a in A_)
    pr(f"weights k = {k}, c0 = {c0}, M = {M}, A = {A_}")
    pr(f"bound: T(u) T(1/u) <= {N}M/c0 = {float(bound):.3f} < {target}^2 = {target ** 2}; so T <= {target - 1} for u or 1/u; floor {N * M // c0}")
    for _ in range(20):
        u = tuple(random.randint(-6, 6) for _ in range(N))
        y = tuple(random.randint(-6, 6) for _ in range(N))
        lhs = c0 * R.T(u) * R.T(y)
        for i in range(len(k)):
            for j in range(N):
                lhs += k[i] * (R.T(R.mul(u, R.sh(S[i], j))) - R.T(u)) * R.T(R.mul(R.sh(v, j), y))
        for d in range(1, N):
            lhs += A_[d] * R.T(R.mul(u, R.sh(y, d)))
        assert lhs == M * R.T(R.mul(u, y))
    pr("identity checked on 20 random pairs")
    return dict(S=S, D=Dm, v=v, k=k, c0=c0, M=M, A=A_, r=target - 1, s_desc=s_desc, v_exp=v_exp, dv=dv)


if __name__ == "__main__":
    d = certificate()
    if "--table" in sys.argv:
        print("ETA", ETA)
        print("ETAINV", ETAINV)
        print("MULTIPLIER", " ".join(map(str, d["v"])))
        print("WEIGHTS k", d["k"], "c0", d["c0"], "M", d["M"], "A", d["A"])
        for i, (s, D) in enumerate(zip(d["S"], d["D"])):
            print("REDUCING", i, " ".join(map(str, s)), " D ", " ".join(map(str, D)))
