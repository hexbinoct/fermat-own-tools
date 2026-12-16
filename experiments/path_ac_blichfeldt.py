"""Path AC: the bound for unique factorisation from a WEIGHTED count of short numbers
(Blichfeldt's averaging argument in whole numbers), against the plain count of path_ab_count.py.

Real numbers at p on n = (p - 1)/2 components, trace form T, n^n Nm(x)^2 <= T(x)^n.

Plain count (entry 45). If more than N numbers have T <= r, an ideal of index N contains
d != 0 with T(d) <= 4r.

Weighted count. Let G(rho) = sum over x with T(x) < rho of (rho - T(x))  (= sum of the plain
counts C(t), t < rho). If G(rho) > rho*N, then some residue class modulo an ideal of index N
contains x_1, ..., x_m with sum (rho - T(x_i)) > rho; so m >= 2, and

    sum_{i<j} T(x_i - x_j) = m*sum T(x_i) - T(sum x_i) <= m*sum T(x_i) < m*(m - 1)*rho,

hence some difference d = x_i - x_j has T(d) < 2*rho, that is T(d) <= 2*rho - 1.

Two stages as in entry 45: only the maximal ideals of index N with M < N <= MH matter (MH
Hermite's bound, M the reach of the table), and N*M must bound the norm:
(2*rho - 1)^n <= n^n * (M*N)^2. Printed: the least M for which a chain of radii covers
(M, MH], for both counts.

The number of x with T(x) <= r: x = y + k*(1, ..., 1) with the sum S of y in a set of n
consecutive whole numbers around 0 (k is then determined), T(x) = T(y) + 2*k*S + n*k^2.

Exact integer arithmetic. Run:  python3 experiments/path_ac_blichfeldt.py [p ...]
"""
import sys
from math import isqrt

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from path_x_real import hermite_bound
from path_ab_count import fibres


def counts(p, rmax):
    """cnt[t] = number of x in Z^n with T(x) = t, for t <= rmax."""
    n = (p - 1) // 2
    lo, hi = -((n - 1) // 2), n // 2            # n consecutive values of the sum
    amax = (rmax + 2 * max(-lo, hi) ** 2) // p + 1
    cnt = [0] * (rmax + 1)
    kmax = isqrt(rmax) + 2
    for (A, S), m in fibres(n, amax).items():
        if not lo <= S <= hi:
            continue
        ty = p * A - 2 * S * S
        for k in range(-kmax, kmax + 1):
            t = ty + 2 * k * S + n * k * k
            if 0 <= t <= rmax:
                cnt[t] += m
    return n, cnt


def least_M(n, MH, level, norm_ok):
    """Least M (searched among the values level(r)) with a chain covering (M, MH].
    level(r): every ideal of index < level(r) gets a short number from radius r;
    norm_ok(r, M, N): that number has norm at most M*N."""
    def works(M):
        L0 = M + 1
        r = 1
        while L0 <= MH:
            best = None
            # the largest radius whose norm bound still fits at index L0
            while norm_ok(r, M, L0):
                if level(r) > L0:
                    best = r
                r += 1
            r = max(1, r - 1)
            if best is None:
                return False
            L0 = level(best)
        return True
    lo, hi = 1, MH
    while lo < hi:                      # monotone in M
        mid = (lo + hi) // 2
        if works(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def weighted_chain(p, M):
    """The greedy chain of levels (rho, L) for the weighted count: start with L0 = M + 1; take
    the largest rho with (2*rho - 1)^n <= n^n*(M*L0)^2 and L = floor((G(rho) - 1)/rho) + 1 > L0
    (every N < L has rho*N < G(rho)); set L0 = L; stop when L > Hermite's bound. Returns the
    list, or None if the chain breaks. Also returns G as a function for cross-checks."""
    MH = hermite_bound(p)[0]
    rmax = 200
    while True:
        n, cnt = counts(p, rmax)
        G, acc, C = [0], 0, 0
        for t in range(rmax + 1):
            C += cnt[t]
            acc += C
            G.append(acc)                      # G[rho] = sum_{t < rho} C(t)
        top = rmax // 2
        if (G[top] - 1) // top > MH:
            break
        rmax *= 2
    out, L0, rho = [], M + 1, 1
    while L0 <= MH:
        best = None
        while rho <= top and (2 * rho - 1) ** n <= n ** n * (M * L0) ** 2:
            if (G[rho] - 1) // rho + 1 > L0:
                best = rho
            rho += 1
        rho = max(1, rho - 1)
        if best is None:
            return None, G
        L0 = (G[best] - 1) // best + 1
        out.append((best, L0))
    return out, G


def main():
    if len(sys.argv) > 2 and sys.argv[1] == "chain":
        p, M = int(sys.argv[2]), int(sys.argv[3])
        ch, _ = weighted_chain(p, M)
        n = (p - 1) // 2
        print(f"p = {p}, M = {M}: " + ("no chain" if ch is None else
              f"{len(ch)} levels, first {ch[0]}, last {ch[-1]}"))
        if ch:
            rho = ch[-1][0]
            lo, hi = (n - 1) // 2, n // 2
            amax = (rho + 2 * hi * hi) // p
            print(f"  largest radius {rho}: sum of squares of y at most {amax}, entries at most"
                  f" {isqrt(amax)}, |k| at most {isqrt(rho // n) + 1}; window of the sum"
                  f" -{lo} .. {hi}; box (2V+1)^n = {(2 * isqrt(amax) + 1) ** n:.3e}")
        return
    ps = [int(a) for a in sys.argv[1:]] or [29, 31, 37, 41, 43, 47]
    for p in ps:
        MH = hermite_bound(p)[0]
        rmax = 200
        while True:
            n, cnt = counts(p, rmax)
            C = [0] * (rmax + 1)
            acc = 0
            for t in range(rmax + 1):
                acc += cnt[t]
                C[t] = acc
            G = [0] * (rmax + 2)                 # G[rho] = sum_{t < rho} C[t]
            for rho in range(1, rmax + 2):
                G[rho] = G[rho - 1] + C[rho - 1]
            if C[rmax // 2] > MH and (G[rmax // 2] - 1) // (rmax // 2) > MH:
                break
            rmax *= 2
        top = rmax // 2

        def lev_plain(r):
            return C[r] if r <= top else MH + 1

        def ok_plain(r, M, N):
            return r <= top and (4 * r) ** n <= n ** n * (M * N) ** 2

        def lev_w(rho):
            # G(rho) > rho*N  for all N < lev
            return (G[rho] - 1) // rho + 1 if rho <= top else MH + 1

        def ok_w(rho, M, N):
            return rho <= top and (2 * rho - 1) ** n <= n ** n * (M * N) ** 2

        Mp = least_M(n, MH, lev_plain, ok_plain)
        Mw = least_M(n, MH, lev_w, ok_w)
        print(f"p = {p}, n = {n}: Hermite {MH}; plain count {Mp}; weighted count {Mw}"
              f"  (ratio {Mp / Mw:.1f})")


if __name__ == "__main__":
    main()
