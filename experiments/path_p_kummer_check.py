"""Path P, units at 11: the finite checks about the KNOWN units.

z is an 11th root of unity, L = 1 - z.  Known units:  -1,  z,  and

    eta_a = (z^a - z^-a)/(z - z^-1) = z^(1-a) (1 + z^2 + ... + z^(2(a-1))),   a = 2, 3, 4, 5.

C = the group they generate.  This script checks three things about C, and none of them says
anything about units outside C (that is the business of path_p_reduce.py).

 (A) KUMMER'S LEMMA INSIDE C.  Modulo 11 the ten-component numbers are the polynomials in L of
     degree < 10 with coefficients modulo 11 (because 11 = unit * L^10).  An 11th power is a
     whole number modulo 11.  So  c = z^k eta_2^r2 ... eta_5^r5 * (11th power)  is a whole
     number modulo L^m  iff  z^k eta^r  is, and there are 11^5 classes (k, r) to look at.
     For every m the script counts the classes that are whole numbers modulo L^m.
     Result wanted: for m = 9 only the class (0; 0,0,0,0).

 (B) THE SAME BY LINEAR ALGEBRA.  The truncated logarithm turns products into sums, so (A) is
     the statement that five rows of numbers modulo 11 are independent; the script prints the
     rows, and a triangular set of units  g_1 = z, g_2, g_4, g_6, g_8  with
     g_i = (whole number)(1 + c L^i + ...): these make the proof of (A) a five-line induction.

 (C) NO NEW 11th ROOTS.  If a unit e (any unit, known or not) has e^11 in C, then e is in C.
     Proof by witness primes: for a prime q = 1 mod 11 and w of order 11 modulo q, z -> w is a
     homomorphism from the ten-component numbers to the residues modulo q, and an 11th power
     goes to an 11th power residue.  x -> x^((q-1)/11) = w^l(x) turns "11th power residue" into
     l(x) = 0 mod 11, and l is additive on products.  If five such maps l have independent rows
     on (z, eta_2, .., eta_5), a product z^k eta^r whose image is an 11th power residue under
     all five has k = r = 0 mod 11.  The script finds the smallest such certificate.

Pure Python, a few seconds.
"""
import sys
from itertools import product

P = 11
N = P - 1                      # polynomials in L modulo L^10


# ---------- polynomials in L modulo (11, L^10) ----------
def pmul(f, g):
    h = [0] * N
    for i, a in enumerate(f):
        if a:
            for j in range(N - i):
                b = g[j]
                if b:
                    h[i + j] = (h[i + j] + a * b) % P
    return h


def ppow(f, e):
    r = [1] + [0] * (N - 1)
    while e:
        if e & 1:
            r = pmul(r, f)
        f = pmul(f, f)
        e >>= 1
    return r


Z = [1, P - 1] + [0] * (N - 2)                 # z = 1 - L


def eta_poly(a):
    s, zz, cur = [0] * N, pmul(Z, Z), [1] + [0] * (N - 1)
    for _ in range(a):
        s = [(u + v) % P for u, v in zip(s, cur)]
        cur = pmul(cur, zz)
    return pmul(ppow(Z, (1 - a) % P), s)


GENS = [("z", Z)] + [(f"eta_{a}", eta_poly(a)) for a in (2, 3, 4, 5)]


def first_nonconstant(f):
    """smallest i >= 1 with coefficient of L^i nonzero (N if none): f is a whole number modulo
    L^i and not modulo L^(i+1)."""
    for i in range(1, N):
        if f[i]:
            return i
    return N


def check_A():
    print("(A) the 11^5 classes z^k eta_2^r2 eta_3^r3 eta_4^r4 eta_5^r5, exponents modulo 11")
    pw = [[ppow(g, e) for e in range(P)] for _, g in GENS]
    hist = [0] * (N + 1)
    examples = {}
    for k in range(P):
        for r2 in range(P):
            f2 = pmul(pw[0][k], pw[1][r2])
            for r3 in range(P):
                f3 = pmul(f2, pw[2][r3])
                for r4 in range(P):
                    f4 = pmul(f3, pw[3][r4])
                    for r5 in range(P):
                        m = first_nonconstant(pmul(f4, pw[4][r5]))
                        hist[m] += 1
                        if m >= 7 and m not in examples and (k, r2, r3, r4, r5) != (0,) * 5:
                            examples[m] = (k, r2, r3, r4, r5)
    assert sum(hist) == P ** 5
    for m in range(2, N + 1):
        cnt = sum(hist[m:])
        print(f"    whole number modulo L^{m:<2d}: {cnt:6d} classes" +
              ("   <- only the trivial class" if cnt == 1 else ""))
    for m, e in sorted(examples.items()):
        print(f"    example: (k; r) = {e} is a whole number modulo L^{m}, not modulo L^{m+1}")
    least = min(m for m in range(2, N + 1) if sum(hist[m:]) == 1)
    print(f"    => inside C: a unit that is a whole number modulo L^{least} is an 11th power; "
          f"L^{least-1} is not enough.")
    return least


# ---------- (B) logarithms ----------
def plog(f):
    inv = pow(f[0], -1, P)
    t = [c * inv % P for c in f]
    t[0] = 0
    out, tk = [0] * N, [1] + [0] * (N - 1)
    for k in range(1, N):
        tk = pmul(tk, t)
        c = pow(k, -1, P) * (1 if k % 2 else P - 1) % P
        out = [(u + c * v) % P for u, v in zip(out, tk)]
    return out


def echelon(rows):
    """row reduce modulo 11, tracking the combinations. returns (reduced rows, combos, pivots)."""
    m = len(rows)
    A = [r[:] + [1 if i == j else 0 for j in range(m)] for i, r in enumerate(rows)]
    ncol = len(rows[0])
    piv, rk = [], 0
    for col in range(ncol):
        p = next((i for i in range(rk, m) if A[i][col]), None)
        if p is None:
            continue
        A[rk], A[p] = A[p], A[rk]
        inv = pow(A[rk][col], -1, P)
        A[rk] = [c * inv % P for c in A[rk]]
        for i in range(m):
            if i != rk and A[i][col]:
                f = A[i][col]
                A[i] = [(x - f * y) % P for x, y in zip(A[i], A[rk])]
        piv.append(col)
        rk += 1
    return [a[:ncol] for a in A[:rk]], [a[ncol:] for a in A[:rk]], piv


def check_B():
    print("\n(B) logarithms modulo (11, L^10); coefficients of L^1 .. L^9")
    rows = []
    for name, g in GENS:
        lg = plog(g)
        rows.append(lg[1:])
        print(f"    log {name:6s} = {lg[1:]}")
    red, comb, piv = echelon(rows)
    print(f"    rank {len(red)} of 5; pivots at L^{[p + 1 for p in piv]}")
    assert len(red) == 5
    print("    triangular units g = z^e1 eta_2^e2 eta_3^e3 eta_4^e4 eta_5^e5 "
          "(exponents modulo 11):")
    for c, p in zip(comb, piv):
        g = [1] + [0] * (N - 1)
        for (name, gen), e in zip(GENS, c):
            g = pmul(g, ppow(gen, e))
        i = first_nonconstant(g)
        lead = g[i] * pow(g[0], -1, P) % P
        assert i == p + 1
        print(f"      exponents {tuple(c)}:  g = n (1 + {lead} L^{i} + ...),  n = {g[0]}")
    # which truncation is needed
    for m in range(2, N + 1):
        r = len(echelon([row[:m - 1] for row in rows])[0])
        print(f"    rank of the logarithms modulo L^{m}: {r}")


# ---------- (C) witness primes ----------
def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def gens_at(w, q):
    """images of z, eta_2..eta_5 under z -> w."""
    out = [w]
    for a in (2, 3, 4, 5):
        s = sum(pow(w, 2 * i, q) for i in range(a)) % q
        out.append(pow(w, (1 - a) % P, q) * s % q)
    return out


def row_for(q, w):
    """l(g) for the five generators: g^((q-1)/11) = (w^((q-1)/11 ... )) -> discrete log base
    the fixed 11th root of unity w0 = w."""
    table = {pow(w, i, q): i for i in range(P)}
    return [table[pow(g, (q - 1) // P, q)] for g in gens_at(w, q)]


def rank_mod(rows):
    return len(echelon(rows)[0]) if rows else 0


def check_C():
    print("\n(C) witness primes q = 1 mod 11 (z -> w, w of order 11 modulo q)")
    qs = [q for q in range(23, 2000, 22) if is_prime(q)]
    # one prime with its ten roots
    single = None
    for q in qs:
        g = 2
        while pow(g, (q - 1) // P, q) == 1:
            g += 1
        w0 = pow(g, (q - 1) // P, q)
        rows = [row_for(q, pow(w0, j, q)) for j in range(1, P)]
        # all rows as logs to the common base w0: row_for uses base w = w0^j, so multiply by j
        rows = [[(j * x) % P for x in r] for j, r in zip(range(1, P), rows)]
        r = rank_mod(rows)
        print(f"    q = {q:4d}, w0 = {w0:4d}: rank of the ten maps on (z, eta_2..eta_5) = {r}")
        if r == 5 and single is None:
            single = (q, w0, rows)
        if q > 200 and single:
            break
    q, w0, rows = single
    print(f"    => the single prime q = {q} is a complete certificate.  Five of its roots:")
    chosen, cur = [], []
    for j, r in zip(range(1, P), rows):
        if rank_mod(cur + [r]) > len(cur):
            cur.append(r)
            chosen.append(j)
    for j, r in zip(chosen, cur):
        w = pow(w0, j, q)
        print(f"       z -> {w:3d}:  images of (z, eta_2..eta_5) = {gens_at(w, q)},"
              f"  exponents l = {r}")
    print("       the 5x5 matrix of exponents has rank 5 modulo 11, so a product "
          "z^k eta^r that is an 11th power\n       of any ten-component number has "
          "k = r2 = r3 = r4 = r5 = 0 modulo 11.")
    # control: an 11th power must give the zero row
    for j in chosen:
        w = pow(w0, j, q)
        assert all(pow(pow(g, P, q), (q - 1) // P, q) == 1 for g in gens_at(w, q))
    # the count the task asked about
    print(f"    (classes eta^r, r != 0, up to powers: (11^4 - 1)/10 = {(P**4 - 1)//10}; with z: "
          f"(11^5 - 1)/10 = {(P**5 - 1)//10}.\n     One certificate per class is not needed: "
          "the maps are additive, so five independent ones settle all classes.)")


def check_U1():
    print("\n(U1) numbers with w * conj(w) = 1: the count")
    print("    w = sum a_i z^i (eleven coefficients, the last one 0).  w conj(w) = 1 gives")
    print("    sum over pairs i<j of (a_i - a_j)^2 = 10.  Eleven integers taking two values")
    print("    v, v+1 with multiplicities m, 11-m give m(11-m):", [m * (P - m) for m in range(1, P)])
    print("    = 10 only for m = 1 or 10: ten equal, one differing by 1, i.e. w = +-z^k.")
    print("    A difference of 2 or more already costs 4 + 9*2 = 22 > 10.")


if __name__ == "__main__":
    least = check_A()
    check_B()
    check_C()
    check_U1()
