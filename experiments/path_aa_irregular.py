"""Path AA: the descent at an irregular prime, with an auxiliary prime in place of the lemma
on units.

The descent on the real numbers (Fermat/Kummer/RealDescent.lean) reaches, with s = x + y,
P = xy and c_j = 2 - t_j, the n = (p - 1)/2 relations

    s^2 - c_j P = c_j eta_j rho_j^p,        eta_j a unit,

in which every quotient eta_i/eta_j is a whole number modulo p, and it continues with any two
of them whose units differ by a p-th power. At a regular prime every such quotient is a p-th
power (the lemma on units). At 37 it is not.

1. The logarithm. V_a = L(eta_a^(p-1) - 1) modulo p for the units eta_2..eta_n
   (path_x_log.py). At a regular prime the n - 1 vectors are independent. Here: their rank
   and the kernel. If the kernel is spanned by one vector r, the units of the subgroup C of
   the known units that are whole numbers modulo p are E^a v^p with E = prod eta_a^(r_a).

2. An auxiliary prime q = kp + 1 and a homomorphism phi to Z/q (t_1 -> w + 1/w, w of order
   p). The class of a nonzero residue x is x^k, a p-th root of one; p-th powers have class 1.
   Printed: the class of E under each of the n homomorphisms (as an exponent of w^k).

3. One view. With eta_j = eta_1 E^(a_j) v_j^p the class of (phi(s)^2 - g_j phi(P))/g_j,
   g_j = phi(c_j), is  const + a_j * class(E)  when the number is not 0. If the a_j are all
   different modulo p, these classes are all different. They depend on tau = phi(s)^2/phi(P)
   alone (up to the constant). Printed: the tau (including "inf" for phi(P) = 0) for which
   the nonzero ones among the n numbers (tau - g_j)/g_j have n different classes ("bad").
   For every other tau two relations have a_i = a_j modulo p, and that pair continues the
   descent.

4. Two views. Two homomorphisms phi_0, phi_1 see the same a_j. For bad tau_0, tau_1 the
   classes must then be proportional: (cl_0(j) - cl_0(l)) class_1(E) =
   (cl_1(j) - cl_1(l)) class_0(E) for all j, l. Printed: the pairs (tau_0, tau_1) for which
   this holds ("consistent"), for phi_0 = the first homomorphism and phi_1 each other one.
   If there is none, some pair of relations always continues the descent.

Exact integer arithmetic. Run:  python3 experiments/path_aa_irregular.py [p [qmax]]
(default 37 and 1000). Lean: Fermat/Kummer/RealDescentPair.lean, AuxPrime.lean,
SaturationIrregular.lean, Fermat/ThirtySeven/Eighteen/.
"""
import sys
from math import lcm

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from path_x_real import Real


def is_prime(m):
    return m > 1 and all(m % d for d in range(2, int(m ** 0.5) + 1))


def log_kernel(p):
    """Rank of the vectors V_a (a = 2..n) modulo p, and a basis of the relations among them."""
    R = Real(p)
    n = R.n
    D = n - 1
    M = lcm(*range(1, D + 1))
    assert M % p
    LC = [(-1) ** (k + 1) * M // k for k in range(1, D + 1)]
    rows = []
    for a in range(2, n + 1):
        z = tuple(c % p for c in R.sub(R.pow(R.eta(a), p - 1), R.ONE))
        acc, pw = R.ZERO, R.ONE
        for c in LC:
            pw = tuple(v % p for v in R.mul(pw, z))
            acc = tuple((u + c * v) % p for u, v in zip(acc, pw))
        rows.append(list(acc))
    m = len(rows)
    A = [r + [int(i == j) for j in range(m)] for i, r in enumerate(rows)]
    rk = 0
    for c in range(n):
        piv = next((i for i in range(rk, m) if A[i][c] % p), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][c], -1, p)
        A[rk] = [x * inv % p for x in A[rk]]
        for i in range(m):
            if i != rk and A[i][c] % p:
                f = A[i][c]
                A[i] = [(x - f * y) % p for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk, [A[i][n:] for i in range(rk, m)], rows


class Aux:
    """The homomorphisms to Z/q, q = kp + 1: phi_j(t_a) = w^(ja) + w^(-ja), j = 1..n."""

    def __init__(self, p, q):
        self.p, self.q, self.n, self.k = p, q, (p - 1) // 2, (q - 1) // p
        self.w = next(pow(g, self.k, q) for g in range(2, q) if pow(g, self.k, q) != 1)
        self.dl = {pow(self.w, c, q): c for c in range(p)}

    def t(self, j, a):
        q, w = self.q, self.w
        return (pow(w, j * a % self.p, q) + pow(w, -j * a % self.p, q)) % q

    def eta(self, j, a):
        """phi_j(eta_a), eta_a = (z^a - z^-a)/(z - z^-1)."""
        q, w, p = self.q, self.w, self.p
        num = (pow(w, j * a % p, q) - pow(w, -j * a % p, q)) % q
        den = (pow(w, j % p, q) - pow(w, -j % p, q)) % q
        return num * pow(den, -1, q) % q

    def cls(self, x):
        return self.dl[pow(x, self.k, self.q)]

    def class_E(self, j, r):
        v = 1
        for a, e in zip(range(2, self.n + 1), r):
            v = v * pow(self.eta(j, a), e, self.q) % self.q
        return self.cls(v)

    def pattern(self, j, tau):
        """Classes of (tau - g_i)/g_i, g_i = phi_j(2 - t_i), i = 1..n; None where it is 0."""
        q = self.q
        out = []
        for i in range(1, self.n + 1):
            g = (2 - self.t(j, i)) % q
            v = pow(g, -1, q) if tau == 'inf' else (tau - g) * pow(g, -1, q) % q
            out.append(None if v == 0 else self.cls(v))
        return out

    def bad(self):
        res = []
        for tau in list(range(self.q)) + ['inf']:
            pt = [c for c in self.pattern(1, tau) if c is not None]
            if len(set(pt)) == len(pt):
                res.append(tau)
        return res


def main():
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 37
    qmax = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
    n = (p - 1) // 2
    rk, ker, _ = log_kernel(p)
    print(f"p = {p}: 1. rank of the {n - 1} logarithm vectors modulo p: {rk}")
    for r in ker:
        print(f"   relation (exponents of eta_2..eta_{n}): {r}")
    if len(ker) != 1:
        print("   (the rest is for a kernel of dimension one)")
        return
    r = ker[0]
    for q in range(p + 1, qmax):
        if q % p != 1 or not is_prime(q):
            continue
        X = Aux(p, q)
        e = [X.class_E(j, r) for j in range(1, n + 1)]
        print(f"2. q = {q} = {X.k}*{p} + 1, w = {X.w}: classes of E under phi_1..phi_{n}: {e}")
        if 0 in e:
            print("   E is a p-th power residue: this prime is of no use")
            continue
        B = X.bad()
        print(f"3. bad tau: {B}  ({len(B)} of {q + 1})")
        allgood = True
        for j in range(2, n + 1):
            cons = []
            for t0 in B:
                p0 = X.pattern(1, t0)
                for t1 in B:
                    p1 = X.pattern(j, t1)
                    idx = [i for i in range(n) if p0[i] is not None and p1[i] is not None]
                    i0 = idx[0]
                    if all(((p0[i] - p0[i0]) * e[j - 1] - (p1[i] - p1[i0]) * e[0]) % p == 0
                           for i in idx):
                        cons.append((t0, t1))
            if cons:
                allgood = False
                print(f"4. phi_1 and phi_{j}: consistent pairs {cons}")
        if allgood:
            print(f"4. no consistent pair of bad tau for phi_1 with any of phi_2..phi_{n}")


if __name__ == "__main__":
    main()
