"""Path K: the lemma on units for exponent 11.

Data for Fermat/Eleven/Units.lean. Nothing here is trusted by the proof; Lean re-checks the
additivity of the cumulants, their values on the five units, and the inverse matrix.

For x = sum a_i zeta^i put m_k(x) = sum a_i i^k (mod 11), k = 0..8. Moments of a product follow
the Leibniz rule, so the cumulants of the normalised moments mu_k = m_k / m_0 are additive on
units. This script

  1. prints the cumulants kappa_1, kappa_2, kappa_4, kappa_6, kappa_8 as polynomials in mu_k;
  2. evaluates them on zeta and on c_a = 1 + zeta + ... + zeta^(a-1), a = 2..5;
  3. prints the determinant of the resulting 5 x 5 matrix modulo 11, and its inverse.

A nonzero determinant is what makes the lemma true at 11. Classically the entries are
B_k (a^k - 1) / k with B_k the Bernoulli numbers, so the determinant is nonzero exactly when 11
divides none of B_2, B_4, B_6, B_8.

Run:  python3 experiments/path_k_cumulants.py
"""
from math import comb

P = 11


# --- 1. cumulants as polynomials: dict (e1..e8) -> coefficient -------------------------------
def padd(a, b, s=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + s * v
        if r[k] == 0:
            del r[k]
    return r


def pmul(a, b):
    r = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(x + y for x, y in zip(k1, k2))
            r[k] = r.get(k, 0) + v1 * v2
    return {k: v for k, v in r.items() if v}


def var(i):
    e = [0] * 8
    e[i - 1] = 1
    return {tuple(e): 1}


def const(c):
    return {tuple([0] * 8): c}


def cumulant_polys():
    kap = {}
    for n in range(1, 9):
        r = var(n)
        for j in range(1, n):
            r = padd(r, pmul(const(comb(n - 1, j - 1)), pmul(kap[j], var(n - j))), -1)
        kap[n] = r
    return kap


def show(poly):
    terms = sorted(poly.items(), key=lambda kv: tuple(-x for x in reversed(kv[0])))
    out = ""
    for k, v in terms:
        mon = " * ".join(
            f"mu{i + 1}" + (f"^{e}" if e > 1 else "")
            for i, e in reversed(list(enumerate(k))) if e)
        c = abs(v)
        t = (f"{c} * " if c != 1 else "") + mon
        out += (" - " if v < 0 else (" + " if out else "")) + t
    return out


# --- 2. values on the five units ---------------------------------------------------------------
def moments(coeffs):
    """coeffs: dict exponent -> coefficient."""
    return [sum(c * (pow(i, k, P) if (i or k) else 1) for i, c in coeffs.items()) % P
            for k in range(9)]


def cumulants(m):
    inv = pow(m[0], P - 2, P)
    mu = [x * inv % P for x in m]
    k = [0] * 9
    for n in range(1, 9):
        k[n] = (mu[n] - sum(comb(n - 1, j - 1) * k[j] * mu[n - j] for j in range(1, n))) % P
    return k


# --- 3. determinant and inverse modulo 11 ------------------------------------------------------
def det(M):
    M = [r[:] for r in M]
    n = len(M)
    d = 1
    for i in range(n):
        piv = next((r for r in range(i, n) if M[r][i] % P), None)
        if piv is None:
            return 0
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            d = -d
        d = d * M[i][i] % P
        inv = pow(M[i][i], P - 2, P)
        for r in range(i + 1, n):
            f = M[r][i] * inv % P
            M[r] = [(x - f * y) % P for x, y in zip(M[r], M[i])]
    return d % P


def inverse(R):
    n = len(R)
    A = [R[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        piv = next(r for r in range(i, n) if A[r][i] % P)
        A[i], A[piv] = A[piv], A[i]
        inv = pow(A[i][i], P - 2, P)
        A[i] = [x * inv % P for x in A[i]]
        for r in range(n):
            if r != i:
                f = A[r][i]
                A[r] = [(x - f * y) % P for x, y in zip(A[r], A[i])]
    return [row[n:] for row in A]


def main():
    kap = cumulant_polys()
    for n in (1, 2, 4, 6, 8):
        print(f"kappa_{n} = {show(kap[n])}")
    print()
    gens = {"zeta": {1: 1}}
    for a in range(2, 6):
        gens[f"c{a}"] = {i: 1 for i in range(a)}
    rows = []
    for name, g in gens.items():
        k = cumulants(moments(g))
        row = [k[1], k[2], k[4], k[6], k[8]]
        rows.append(row)
        print(f"{name:5s} (kappa_1, kappa_2, kappa_4, kappa_6, kappa_8) = {row}")
    print()
    print("determinant mod 11:", det(rows))
    print("inverse mod 11:    ", inverse(rows))


if __name__ == "__main__":
    main()
