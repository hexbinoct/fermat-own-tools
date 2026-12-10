"""Path X, units at a prime p: the linear programme for the reduction identity.

General version of experiments/path_w_units_lp.py (p = 13). For units s (reducing) and v
(multiplier) and all u, y, with sigma the conjugation,

    sum_j [T(u sigma^j s) - T(u)] T(sigma^j v y) = sum_d D(d) T(u sigma^d y),
    D(d) = T(s sigma^d v) - T(v) = sum_j (s_j^2 - 1) v_(j+d)^2

(s_j, v_j the conjugates). If weights k >= 0 on pairs (s, v) make sum k D(d) <= -1 for every
d != 0, then a unit u that no reducing unit makes smaller has

    T(u) T(1/u) <= n (1 + sum k D(0)).

The programme minimises the right-hand side. Floating point: a search, not a proof.

Run:  python3 experiments/path_x_units_lp.py p [E] [T bound for s] [T bound for v]
Needs numpy and scipy.
"""
import itertools
import math
import sys

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from path_x_real import Real


def main():
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 17
    E = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    TS = float(sys.argv[3]) if len(sys.argv) > 3 else 60
    TV = float(sys.argv[4]) if len(sys.argv) > 4 else 3000
    R = Real(p)
    n = R.n
    x = tuple(range(3, 3 + n))
    assert np.allclose(R.emb(R.sh(x)), np.roll(R.emb(x), -1)) or np.allclose(R.emb(R.sh(x)), np.roll(R.emb(x), 1))
    back = np.allclose(R.emb(R.sh(x)), np.roll(R.emb(x), 1))
    le = np.array([np.log(np.abs(R.emb(R.eta(a)))) for a in range(2, n + 1)])   # (n-1) x n
    for a in range(2, n + 1):
        assert abs(R.norm(R.eta(a))) == 1
    exps = np.array(list(itertools.product(range(-E, E + 1), repeat=n - 1)))
    sq = np.exp(2 * (exps @ le))
    tt = sq.sum(axis=1)
    print(len(exps), "units in the box")
    si = np.where((tt <= TS) & (np.abs(exps).sum(axis=1) > 0))[0]
    vi = np.where(tt <= TV)[0]
    print(len(si), "reducing units with T <=", TS, ";", len(vi), "multipliers with T <=", TV)
    Sm = sq[si] - 1
    Vm = sq[vi]
    ns, nv = len(si), len(vi)
    Dall = np.stack([Sm @ np.roll(Vm, -d, axis=1).T for d in range(n)])   # n x ns x nv
    Dflat = Dall.reshape(n, ns * nv)
    keep = np.where(Dflat[1:].min(axis=0) < 0)[0]
    print(len(keep), "candidate pairs")
    res = linprog(Dflat[0, keep], A_ub=Dflat[1:, keep], b_ub=-np.ones(n - 1),
                  bounds=[(0, None)] * len(keep), method="highs")
    print(res.status, res.message)
    if res.success:
        b = n * (1 + res.fun)
        print("bound on T(u)T(1/u):", b, " sqrt:", b ** 0.5)
        for i in np.where(res.x > 1e-9)[0]:
            pr = keep[i]
            a, c = divmod(pr, nv)
            print("  k=%.8g" % res.x[i], "s", tuple(int(e) for e in exps[si[a]]), "T=%.1f" % tt[si[a]],
                  " v", tuple(int(e) for e in exps[vi[c]]), "T=%.1f" % tt[vi[c]],
                  "shift backwards" if back else "", np.round(Dflat[:, pr], 2))


if __name__ == "__main__":
    main()
