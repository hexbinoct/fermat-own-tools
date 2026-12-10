"""Path X: the real numbers at a prime p, on n = (p - 1)/2 whole-number components.

General version of experiments/path_w_units_cert.py (which is p = 13). The numbers are
x = sum_i x[i] * t_(EXP[i]) with t_k = z^k + z^(-k), z a p-th root of unity, and
EXP[i] = +-g^i modulo p for a primitive root g, so that the conjugation z -> z^g is the cyclic
shift of the components. 1 = (-1, ..., -1).

    T(x) = sum of the squares of the conjugates = p * sum x_i^2 - 2 * (sum x_i)^2
    norm(x) = product of the conjugates

Used by the other path_x_*.py files. Run by itself it prints, for p = 17:

 1. the bound from Hermite's inequality. For a lattice of rank n with a positive form of
    determinant D there is a nonzero vector with value^n <= (4/3)^(n(n-1)/2) * D. An ideal I
    of index N has D = N^2 * p^(n-1), and |norm|^2 <= (T/n)^n, so I contains a nonzero a with

        |norm(a)| <= M * N,     M^2 = (4/3)^(n(n-1)/2) * p^(n-1) / n^n.

 2. the prime powers q^f <= M that can be the size of a residue field (q^f = +-1 mod p, or
    q = p), and for each such q a number of norm +-q^f, found by search in a small box.

Exact integer arithmetic, except the search, which uses floating point to find candidates and
then checks them exactly.
"""
import itertools
import math
import sys
from fractions import Fraction as F


def primitive_root(p):
    for g in range(2, p):
        x, seen = 1, set()
        for _ in range(p - 1):
            x = x * g % p
            seen.add(x)
        if len(seen) == p - 1:
            return g


class Real:
    def __init__(self, p, g=None):
        self.p = p
        self.n = n = (p - 1) // 2
        self.g = g or primitive_root(p)
        self.EXP = [self.fold(pow(self.g, i, p)) for i in range(n)]
        assert sorted(self.EXP) == list(range(1, n + 1))
        self.IDX = {k: i for i, k in enumerate(self.EXP)}
        self.ONE = (-1,) * n
        self.ZERO = (0,) * n

    def fold(self, k):
        k %= self.p
        return min(k, self.p - k)

    def mul(self, x, y):
        n = self.n
        a = [0] * (n + 1)
        E = self.EXP
        for i in range(n):
            if x[i]:
                for j in range(n):
                    c = x[i] * y[j]
                    if c:
                        a[self.fold(E[i] + E[j])] += c
                        a[self.fold(E[i] - E[j])] += c
        return tuple(a[E[i]] - 2 * a[0] for i in range(n))

    def sh(self, x, d=1):
        d %= self.n
        return tuple(x[-d:]) + tuple(x[:-d]) if d else tuple(x)

    def T(self, x):
        s = sum(x)
        return self.p * sum(a * a for a in x) - 2 * s * s

    def tk(self, *ks):
        v = [0] * self.n
        for k in ks:
            k = self.fold(k)
            if k == 0:
                v = [a - 2 for a in v]
            else:
                v[self.IDX[k]] += 1
        return tuple(v)

    def add(self, x, y):
        return tuple(a + b for a, b in zip(x, y))

    def sub(self, x, y):
        return tuple(a - b for a, b in zip(x, y))

    def scal(self, c, x):
        return tuple(c * a for a in x)

    def int(self, c):
        return (-c,) * self.n

    def as_int(self, x):
        assert len(set(x)) == 1, x
        return -x[0]

    def cofactor(self, x, lo=1, hi=None):
        """Product of the conjugates sh^lo(x) ... sh^(hi-1)(x)."""
        hi = self.n if hi is None else hi
        r = self.ONE
        for d in range(lo, hi):
            r = self.mul(r, self.sh(x, d))
        return r

    def norm(self, x):
        return self.as_int(self.mul(x, self.cofactor(x)))

    def inverse(self, x):
        c = self.cofactor(x)
        nm = self.as_int(self.mul(x, c))
        assert nm in (1, -1)
        return self.scal(nm, c)

    def divides(self, a, x):
        """Whether a divides x, and the quotient."""
        c = self.cofactor(a)
        nm = self.as_int(self.mul(a, c))
        y = self.mul(x, c)
        # y / nm must have whole-number components; a whole number m is (-m, ..., -m), and
        # the components are unique, so divide componentwise
        if all(v % nm == 0 for v in y):
            return True, tuple(v // nm for v in y)
        return False, None

    def pow(self, x, k):
        r = self.ONE
        for _ in range(k):
            r = self.mul(r, x)
        return r

    def eta(self, k):
        """z^(k-1) + z^(k-3) + ... + z^(-(k-1)), k = 2 .. n."""
        ks = list(range(k - 1, 0, -2))
        r = self.tk(*ks)
        if k % 2 == 1:
            r = self.add(r, self.ONE)
        return r

    def emb(self, x):
        """The conjugates as floating point numbers, in the order of the shift."""
        p, n = self.p, self.n
        return [sum(x[i] * 2 * math.cos(2 * math.pi * self.EXP[i] * pow(self.g, j, p) / p)
                    for i in range(n)) for j in range(n)]


def hermite_bound(p):
    n = (p - 1) // 2
    # M^2 = (4/3)^(n(n-1)/2) p^(n-1) / n^n, as an exact fraction; M = floor of its root
    e = n * (n - 1) // 2
    sq = F(4 ** e * p ** (n - 1), 3 ** e * n ** n)
    M = math.isqrt(sq.numerator // sq.denominator)
    while F(M + 1) ** 2 <= sq:
        M += 1
    while F(M) ** 2 > sq:
        M -= 1
    return M, sq


def residue_sizes(p, M):
    """Prime powers q^f <= M with q^f = +-1 (mod p); and p itself."""
    out = []
    for q in range(2, M + 1):
        if any(q % d == 0 for d in range(2, math.isqrt(q) + 1)):
            continue
        if q == p:
            continue
        k, f = q, 1
        while k <= M:
            if k % p in (1, p - 1):
                out.append((q, f, k))
            k *= q
            f += 1
    return out


def main():
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 17
    R = Real(p)
    n = R.n
    print(f"p = {p}, n = {n}, g = {R.g}, EXP = {R.EXP}")
    x = tuple(range(3, 3 + n))
    y = tuple((-1) ** i * (i + 2) for i in range(n))
    assert R.mul(x, R.ONE) == x and R.mul(x, y) == R.mul(y, x)
    assert R.sh(R.mul(x, y)) == R.mul(R.sh(x), R.sh(y))
    assert R.T(x) == sum(R.T(R.sh(x, 0)) for _ in range(1))
    tr = R.ZERO
    sq = R.mul(x, x)
    for d in range(n):
        tr = R.add(tr, R.sh(sq, d))
    assert R.as_int(tr) == R.T(x)
    M, sqv = hermite_bound(p)
    print(f"Hermite: M^2 = {float(sqv):.2f}, M = {M}")
    sizes = residue_sizes(p, M)
    print("residue field sizes q^f <= M with q^f = +-1 mod p:", sizes)
    qs = sorted(set(q for q, f, k in sizes))
    print(f"{len(qs)} primes need generators:", qs)
    # search for generators: the smallest f per prime q
    need = {}
    for q, f, k in sizes:
        need.setdefault(q, k)
    targets = {k: q for q, k in need.items()}
    found = {}
    B = 1
    import numpy as np
    cosm = np.array([[2 * math.cos(2 * math.pi * R.EXP[i] * pow(R.g, j, p) / p) for i in range(n)]
                     for j in range(n)])
    while len(found) < len(targets) and B <= 3:
        rng = range(-B, B + 1)
        pts = np.array(list(itertools.product(rng, repeat=n - 1)))
        for last in rng:
            full = np.concatenate([pts, np.full((len(pts), 1), last)], axis=1)
            nm = np.abs(np.prod(full @ cosm.T, axis=1))
            for k in targets:
                if k in found:
                    continue
                hit = np.where(np.abs(nm - k) < 1e-6 * max(1, k))[0]
                for h in hit:
                    cand = tuple(int(v) for v in full[h])
                    if abs(R.norm(cand)) == k:
                        if k not in found or R.T(cand) < R.T(found[k]):
                            found[k] = cand
        B += 1
    for k in sorted(targets):
        if k in found:
            print(f"  q = {targets[k]}: norm {R.norm(found[k])}, generator {found[k]}, T = {R.T(found[k])}")
        else:
            print(f"  q = {targets[k]}: no element of norm {k} found in the box")


if __name__ == "__main__":
    main()
