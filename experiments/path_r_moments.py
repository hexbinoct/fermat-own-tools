"""Path R: moments and cumulants in the explicit ring of ten-component numbers.

Data for Fermat/Zeta11/Kummer.lean. Nothing here is trusted by the proof; Lean re-checks every
identity, the values of the cumulants on the five known units, and the inverse matrix.

A number is x = x_0 + x_1 zeta + ... + x_9 zeta^9 with 1 + zeta + ... + zeta^10 = 0. Its k-th
moment is the whole number  m_k(x) = sum_i i^k x_i  (0^0 = 1).

1. The rule of Leibniz modulo 11. For k = 0..8,

       m_k(x y) = sum_j C(k, j) m_j(x) m_{k-j}(y) + 11 W_k(x, y)

   with W_k bilinear with whole coefficients. Reason: component c of x y is
   sum_{i+j = c mod 11} x_i y_j - sum_{i+j = 10 mod 11} x_i y_j, so the coefficient of x_i y_j
   in m_k(x y) is c^k when c = (i + j) mod 11 <= 9 and -(0^k + 1^k + ... + 9^k) when c = 10;
   in both cases it is (i + j)^k modulo 11, because 0^k + 1^k + ... + 10^k = 0 mod 11 for
   0 <= k <= 9. The coefficient of x_i y_j in W_k is 0 when i + j <= 9 and depends only on
   i + j otherwise. This script computes the coefficients of W_k, checks the identity on random
   numbers, and prints the nine identities as Lean text (option --lean).

2. The five cumulants kappa_1, kappa_2, kappa_4, kappa_6, kappa_8 of the normalised moments
   m_k / m_0 modulo 11, on the units zeta and eta_a = (zeta^a - zeta^-a)/(zeta - zeta^-1),
   a = 2..5: the 5 x 5 matrix, its determinant modulo 11 and its inverse.

   Classically row eta_a is B_k (a^k - 1) / k (k = 2, 4, 6, 8; first entry 0 because eta_a is
   real), so the determinant is nonzero exactly when 11 divides none of the Bernoulli numbers
   B_2, B_4, B_6, B_8: 11 is a regular prime.

Run:  python3 experiments/path_r_moments.py [--lean]
"""
import random
import sys
from math import comb

P = 11


def pw(i, k):
    return 1 if k == 0 else i ** k


def mom(k, x):
    return sum(pw(i, k) * x[i] for i in range(10))


def mul(x, y):
    """Product in Z[zeta], zeta^10 = -1 - zeta - ... - zeta^9."""
    r = [0] * 11
    for i in range(10):
        for j in range(10):
            r[(i + j) % 11] += x[i] * y[j]
    return [r[c] - r[10] for c in range(10)]


# --- 1. the witnesses W_k ---------------------------------------------------------------------
def witness(k):
    """w[i][j] = coefficient of x_i y_j in W_k."""
    w = [[0] * 10 for _ in range(10)]
    for i in range(10):
        for j in range(10):
            c = (i + j) % 11
            left = pw(c, k) if c <= 9 else -sum(pw(cc, k) for cc in range(10))
            right = sum(comb(k, l) * pw(i, l) * pw(j, k - l) for l in range(k + 1))
            assert (left - right) % P == 0, (k, i, j)
            w[i][j] = (left - right) // P
    return w


def check_witness(k, w, trials=200):
    rng = random.Random(1000 + k)
    for _ in range(trials):
        x = [rng.randint(-50, 50) for _ in range(10)]
        y = [rng.randint(-50, 50) for _ in range(10)]
        lhs = mom(k, mul(x, y))
        rhs = sum(comb(k, l) * mom(l, x) * mom(k - l, y) for l in range(k + 1))
        rhs += P * sum(w[i][j] * x[i] * y[j] for i in range(10) for j in range(10))
        assert lhs == rhs, k


def overflow_coeffs(w):
    """W_k = sum_{s=10}^{18} c_s ov_s, with ov_s = sum_{i+j=s} x_i y_j the part of the product of
    the two rows that falls beyond zeta^9. Returns [c_10, ..., c_18]."""
    c = {}
    for i in range(10):
        for j in range(10):
            if i + j <= 9:
                assert w[i][j] == 0
            else:
                assert c.setdefault(i + j, w[i][j]) == w[i][j]
    return [c[s] for s in range(10, 19)]


def wrap(chunks, indent, width=100):
    """Join chunks with spaces into lines of at most `width`, continuation lines indented."""
    out, cur = [], ""
    for ch in chunks:
        if cur and len(cur) + 1 + len(ch) > width:
            out.append(cur)
            cur = indent + "  " + ch
        else:
            cur = indent + ch if not cur else cur + " " + ch
    out.append(cur)
    return out


def plus(terms):
    return [t if n == 0 else "+ " + t for n, t in enumerate(terms)]


def lean_overflow():
    out = []
    for s in range(10, 19):
        if out:
            out.append("")
        out.append(f"/-- The products `xᵢ·yⱼ` with `i + j = {s}`. -/")
        out.append(f"def ov{s} (x y : Z11) : ℤ :=")
        out += wrap(plus([f"x.a{i} * y.a{s - i}" for i in range(s - 9, 10)]), "  ")
    return out


def lean_leibniz(k, w):
    """The rule of Leibniz at order k as a Lean theorem with its witness."""
    main = []
    for l in range(k + 1):
        c = comb(k, l)
        main.append(("" if c == 1 else f"{c} * ") + f"mom {l} x * mom {k - l} y")
    cs = overflow_coeffs(w)
    assert all(c <= 0 for c in cs)
    wit = [("" if c == -1 else f"{-c} * ") + f"ov{s} x y" for s, c in zip(range(10, 19), cs) if c]
    wit = plus(wit)
    if len(wit) == 1:
        wit = ["- 11 * " + wit[0] + " := by"]
    else:
        wit[0] = "- 11 * (" + wit[0]
        wit[-1] += ") := by"
    out = [f"theorem mom_mul_{k} (x y : Z11) :"]
    out += wrap([f"mom {k} (x * y) ="] + plus(main) + wit, "    ")
    out.append("  leibniz")
    return out


# --- 2. cumulants of the five units -----------------------------------------------------------
UNITS = {
    "zeta": [0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    "eta2": [-1, 0, -1, -1, -1, -1, -1, -1, -1, -1],
    "eta3": [1, 0, 1, 0, 0, 0, 0, 0, 0, 1],
    "eta4": [-1, 0, -1, 0, -1, -1, -1, -1, 0, -1],
    "eta5": [1, 0, 1, 0, 1, 0, 0, 1, 0, 1],
}


def kappas(m):
    """kappa_1, 2, 4, 6, 8 of normalised moments m[0] = 1, m[1..8], modulo P."""
    kap = {}
    for n in range(1, 9):
        kap[n] = (m[n] - sum(comb(n - 1, j - 1) * kap[j] * m[n - j] for j in range(1, n))) % P
    return [kap[1], kap[2], kap[4], kap[6], kap[8]]


def unit_row(x):
    m0 = mom(0, x) % P
    inv = pow(m0, P - 2, P)
    return inv, kappas([mom(k, x) * inv % P for k in range(9)])


def det_mod(M):
    M = [r[:] for r in M]
    n, d = len(M), 1
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] % P), None)
        if piv is None:
            return 0
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d = d * M[c][c] % P
        inv = pow(M[c][c], P - 2, P)
        for r in range(c + 1, n):
            f = M[r][c] * inv % P
            M[r] = [(a - f * b) % P for a, b in zip(M[r], M[c])]
    return d % P


def inv_mod(M):
    n = len(M)
    A = [[v % P for v in r] + [int(i == j) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c])
        A[c], A[piv] = A[piv], A[c]
        inv = pow(A[c][c], P - 2, P)
        A[c] = [v * inv % P for v in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(a - f * b) % P for a, b in zip(A[r], A[c])]
    return [r[n:] for r in A]


def matmul(A, B):
    n = len(A)
    return [[sum(A[i][l] * B[l][j] for l in range(n)) % P for j in range(n)] for i in range(n)]


def main():
    lean = "--lean" in sys.argv
    for k in range(10):
        assert sum(pw(c, k) for c in range(11)) % P == 0
    ws = {}
    for k in range(9):
        ws[k] = witness(k)
        check_witness(k, ws[k])
    print("Leibniz rule modulo 11 with whole witnesses W_0..W_8: checked on random numbers.")
    for k in range(9):
        nz = sum(1 for i in range(10) for j in range(10) if ws[k][i][j])
        big = max(abs(ws[k][i][j]) for i in range(10) for j in range(10))
        print(f"  W_{k}: {nz} monomials, largest coefficient {big}")
    if lean:
        print()
        print("\n".join(lean_overflow()))
        for k in range(9):
            print()
            print("\n".join(lean_leibniz(k, ws[k])))

    print("\nCumulants (kappa_1, kappa_2, kappa_4, kappa_6, kappa_8) modulo 11:")
    R = []
    for name, x in UNITS.items():
        inv, row = unit_row(x)
        R.append(row)
        print(f"  {name}: m_0 = {mom(0, x)}, 1/m_0 = {inv} mod 11, row {row}")
    print("determinant modulo 11:", det_mod(R))
    S = inv_mod(R)
    one = [[int(i == j) for j in range(5)] for i in range(5)]
    assert matmul(R, S) == one and matmul(S, R) == one
    print("inverse matrix modulo 11:")
    for r in S:
        print("  ", r)


if __name__ == "__main__":
    main()
