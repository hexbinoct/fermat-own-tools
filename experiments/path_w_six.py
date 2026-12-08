"""Path W: the six-component numbers at 13, and whether they divide with remainder.

The real numbers built from a 13th root of unity z are the whole-number combinations of
t_k = z^k + z^-k, k = 1..6 (t_1 + ... + t_6 = -1). T(x) = sum of the squares of the six real
values = 13*sum(a_k^2) - 2*(sum a_k)^2. The inequality of the means gives |norm| < 1 as soon as
T < 6. Entry 33 found a point at distance 455/72 > 6 from the lattice, so "take the nearest
lattice point in T" does not prove division with remainder at 13.

Idea tested here (classical in spirit: weighted forms, as in Lenstra's and McKenna's work on
Euclidean cyclotomic fields; recalled, not checked): the norm does not change when the point
is multiplied by a unit, but T does. So a point t is fine as soon as SOME unit u brings u*t
within T-distance 6 of the lattice. Question: is that true for every point, and with what
margin?

 part 1: the bad point of entry 33 under multiplication by units;
 part 2: random points and a crude hill climb, to estimate the worst case of
         f(t) = min over a set of units u of dist_T(u*t, lattice)^2.

Floating point in part 2 (estimates only); exact rationals in part 1.
"""
import random
import sys
from fractions import Fraction as F
from itertools import product

P, N = 13, 6


def fold(k):
    k %= P
    return min(k, P - k)


def mul(x, y):
    """Product of two six-component numbers (coefficient lists on t_1..t_6)."""
    r = [0] * (N + 1)                 # index 0 collects the multiples of t_0 = 2
    for i in range(1, N + 1):
        for j in range(1, N + 1):
            c = x[i - 1] * y[j - 1]
            if c:
                r[fold(i + j)] += c
                r[fold(i - j)] += c
    # t_0 = 2 = -2 (t_1 + ... + t_6)
    return [r[k] - 2 * r[0] for k in range(1, N + 1)]


ONE = [-1] * N


def T(d):
    s = sum(d)
    return P * sum(a * a for a in d) - 2 * s * s


def t(k):
    v = [0] * N
    v[k - 1] = 1
    return v


def add(*xs):
    return [sum(c) for c in zip(*xs)]


# the classical units (z^a - z^-a)/(z - z^-1), a = 2..6
ETA = {2: t(1), 3: add(ONE, t(2)), 4: add(t(1), t(3)), 5: add(ONE, t(2), t(4)),
       6: add(t(1), t(3), t(5))}


def matrix(u):
    """Multiplication by u as a matrix on coordinates."""
    cols = [mul(u, t(k)) for k in range(1, N + 1)]
    return [[cols[j][i] for j in range(N)] for i in range(N)]


def apply(M, v):
    return [sum(M[i][j] * v[j] for j in range(N)) for i in range(N)]


def det(M):
    M = [[F(x) for x in row] for row in M]
    d = F(1)
    for i in range(N):
        p = next((r for r in range(i, N) if M[r][i] != 0), None)
        if p is None:
            return 0
        if p != i:
            M[i], M[p] = M[p], M[i]
            d = -d
        d *= M[i][i]
        for r in range(i + 1, N):
            f = M[r][i] / M[i][i]
            for c in range(i, N):
                M[r][c] -= f * M[i][c]
    return d


def dist(v):
    """Squared T-distance from v to the lattice: exact minimum over shifts.

    For this form the minimum over v + Z^6 is reached at a point obtained from the rounded
    fractional parts by raising the k smallest or lowering the k largest by one (the form is
    13*sum d^2 - 2*(sum d)^2); all 13 candidates are tried.
    """
    d = [x - round(x) for x in v]
    best = T(d)
    order = sorted(range(N), key=lambda i: d[i])
    for sign, idx in ((1, order), (-1, order[::-1])):
        e = d[:]
        for i in idx:
            e[i] += sign
            best = min(best, T(e))
    return best


def dist_brute(v):
    d = [x - round(x) for x in v]
    return min(T([d[i] + s[i] for i in range(N)]) for s in product((-1, 0, 1), repeat=N))


def units(depth):
    """Products of the eta_a and their inverses, exponents bounded by depth (as matrices)."""
    gens = []
    for a in range(2, 7):
        gens.append(ETA[a])
    # inverses: eta_a^-1 is found by solving, here by the adjugate through conjugates
    out = {tuple(ONE): matrix(ONE)}
    frontier = [ONE]
    invs = []
    for g in gens:
        # inverse = product of the other five conjugates (norm is +-1)
        conj = [g]
        for _ in range(5):
            conj.append(shift(conj[-1]))
        inv = ONE
        for c in conj[1:]:
            inv = mul(inv, c)
        n = mul(inv, g)
        if n != ONE:
            inv = [-x for x in inv]
        assert mul(inv, g) == ONE
        invs.append(inv)
    steps = gens + invs
    for _ in range(depth):
        new = []
        for u in frontier:
            for g in steps:
                w = mul(u, g)
                key = tuple(w)
                neg = tuple(-x for x in w)
                if key not in out and neg not in out:
                    out[key] = matrix(w)
                    new.append(w)
        frontier = new
    return out


def shift(x):
    """The conjugation z -> z^2: t_k -> t_(2k)."""
    r = [0] * N
    for k in range(1, N + 1):
        r[fold(2 * k) - 1] += x[k - 1]
    return r


def main():
    depth = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    for a in ETA:
        assert abs(det(matrix(ETA[a]))) == 1
    U = units(depth)
    print(f"{len(U)} units up to sign (words of length <= {depth} in eta_2..eta_6 and inverses)")
    random.seed(1)
    for _ in range(200):
        v = [random.random() for _ in range(N)]
        assert abs(dist(v) - dist_brute(v)) < 1e-9
    print("part 1: the point with coordinates (2i - 1)/12")
    t0 = [F(2 * i - 1, 12) for i in range(1, N + 1)]
    d0 = dist(t0)
    vals = sorted((dist(apply(M, t0)), key) for key, M in U.items())
    print(f"   distance without units {d0} = {float(d0):.4f}; best with a unit {vals[0][0]} = "
          f"{float(vals[0][0]):.4f} (unit {vals[0][1]}); limit 6")

    def f(v):
        return min(dist(apply(M, v)) for M in U.values())

    print(f"part 2: {samples} random points, then hill climbing from the worst ones")
    pts = []
    for _ in range(samples):
        v = [random.random() for _ in range(N)]
        pts.append((f(v), dist(v), v))
    pts.sort(reverse=True)
    print(f"   worst f over the sample: {pts[0][0]:.4f}   (plain distance there: {pts[0][1]:.4f});"
          f"  worst plain distance: {max(p[1] for p in pts):.4f}")
    best = pts[0]
    for start in pts[:6]:
        cur, v = start[0], start[2][:]
        step = 0.05
        while step > 1e-4:
            improved = False
            for _ in range(60):
                w = [x + random.uniform(-step, step) for x in v]
                fw = f(w)
                if fw > cur:
                    cur, v, improved = fw, w, True
            if not improved:
                step /= 2
        print(f"   local maximum of f: {cur:.4f} at {[round(x % 1, 4) for x in v]}")
        if cur > best[0]:
            best = (cur, None, v)
    print(f"   estimate of the worst case of f: {best[0]:.4f}  (limit 6)")


if __name__ == "__main__":
    main()
