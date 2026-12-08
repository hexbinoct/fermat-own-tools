"""Path W, units at 13: the linear programme for the reduction identity, on a larger pool.

experiments/path_w_units.py sets up the identity and tries it with exact arithmetic on the units
that are words of length <= 3 in eta_2..eta_6: with multipliers of T <= 400 the programme is
INFEASIBLE. Here the pool is a box of exponents |e_a| <= E and the real values are floating
point, so this is a search, not a proof: it prints the best bound on T(u) T(1/u) for a unit u
that the reducing units cannot make smaller, and the pairs (s, v) with their weights.

Result (E = 2, multipliers up to T = 3000): bound 1276.9, so T <= 35 for u or 1/u; five
reducing units and one multiplier v = eta^(-2, 1, -1, 0, -1) with T = 2689 are used. With
E = 3 and multipliers up to T = 40000 the bound is 1225.9, still 35. There are 342 nonzero
sextuples with T <= 35 (experiments/path_w_six.py has T).

Run:  python3 experiments/path_w_units_lp.py [E] [T bound for s] [T bound for v]
Needs numpy and scipy.
"""
import itertools, math, sys
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from path_w_six import ETA, N, ONE, T, mul, shift
E = int(sys.argv[1]) if len(sys.argv) > 1 else 2
TS = float(sys.argv[2]) if len(sys.argv) > 2 else 60
TV = float(sys.argv[3]) if len(sys.argv) > 3 else 3000
g = [1, 2, 4, 8, 3, 6]          # z -> z^(2^j)
def emb(x):
    return np.array([sum(x[k-1] * 2 * math.cos(2 * math.pi * k * gg / 13) for k in range(1, 7)) for gg in g])
# check: shift corresponds to rotating the embedding vector
x = [3, -1, 4, 1, -5, 9]
assert np.allclose(emb(shift(x)), np.roll(emb(x), -1)), (emb(shift(x)), emb(x))
le = np.array([np.log(np.abs(emb(ETA[a]))) for a in range(2, 7)])   # 5 x 6
units = []
for e in itertools.product(range(-E, E + 1), repeat=5):
    lv = np.array(e) @ le
    sq = np.exp(2 * lv)
    units.append((e, sq))
print(len(units), "units in the box")
S = [(e, sq) for e, sq in units if sq.sum() <= TS and any(e)]
V = [(e, sq) for e, sq in units if sq.sum() <= TV]
print(len(S), "reducing units with T <=", TS, ";", len(V), "multipliers with T <=", TV)
# D_i(d) = sum_j (s_j^2 - 1) v_(j+d)^2
Sm = np.array([sq - 1 for e, sq in S])            # ns x 6
Vm = np.array([sq for e, sq in V])                # nv x 6
rows = []
idx = []
for d in range(6):
    rows.append(Sm @ np.roll(Vm, -d, axis=1).T)    # ns x nv : sum_j Sm[s,j] * Vm[v,j+d]
Dall = np.stack(rows)                              # 6 x ns x nv
ns, nv = Sm.shape[0], Vm.shape[0]
Dflat = Dall.reshape(6, ns * nv)
keep = np.where(Dflat[1:].min(axis=0) < 0)[0]
print(len(keep), "candidate pairs")
res = linprog(Dflat[0, keep], A_ub=Dflat[1:, keep], b_ub=-np.ones(5), bounds=[(0, None)] * len(keep), method="highs")
print(res.status, res.message)
if res.success:
    print("bound on T(u)T(1/u):", 6 * (1 + res.fun), " sqrt:", (6 * (1 + res.fun)) ** 0.5)
    for i in np.where(res.x > 1e-9)[0]:
        p = keep[i]; si, vi = divmod(p, nv)
        print("  k=%.6g" % res.x[i], "s", S[si][0], "T=%.1f" % S[si][1].sum(), " v", V[vi][0], "T=%.1f" % V[vi][1].sum(), np.round(Dflat[:, p], 2))
