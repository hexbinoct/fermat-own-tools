"""Path H: the lemma a root-of-unity descent would need, tested directly.

The only symmetries of x^p + y^p = z^p not yet used multiply a variable by a p-th root of
unity z. Using them means computing with numbers a_0 + a_1 z + ... + a_{p-2} z^{p-2}, and the
descent (for p = 5 this is what Fermat/Five does in disguise) needs, at the step where a unit
appears, the following

  UNIT LEMMA(p): a unit that is congruent to an ordinary integer modulo p is a p-th power.

Explicit units exist for every p:  e_a = z^((1-a)/2) (1 - z^a)/(1 - z),  a = 2..(p-1)/2.
A product  prod e_a^(k_a)  is an integer mod p  iff  sum k_a * log(e_a / a) = 0  in
F_p[L]/(L^(p-1)), L = 1 - z  (the truncated logarithm is exact there).  So the lemma fails for
these units exactly when the rows log(e_a / a) are linearly DEPENDENT modulo p.

No theory about Bernoulli numbers or class numbers is used: this is linear algebra mod p.
"""
import sys
from sympy import primerange


def mul(f, g, p, n):
    h = [0] * n
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                if i + j >= n:
                    break
                h[i + j] = (h[i + j] + a * b) % p
    return h


def power(f, e, p, n):
    r = [1] + [0] * (n - 1)
    while e:
        if e & 1:
            r = mul(r, f, p, n)
        f = mul(f, f, p, n)
        e >>= 1
    return r


def log_row(a, p):
    n = p - 1
    zeta = [1, p - 1] + [0] * (n - 2)          # z = 1 - L
    j = (1 - a) * pow(2, -1, p) % p
    s, zi = [0] * n, [1] + [0] * (n - 1)
    for _ in range(a):                           # 1 + z + ... + z^(a-1)
        s = [(u + v) % p for u, v in zip(s, zi)]
        zi = mul(zi, zeta, p, n)
    eps = mul(power(zeta, j, p, n), s, p, n)
    inv = pow(eps[0], -1, p)
    t = [c * inv % p for c in eps]
    t[0] = 0                                     # t = u - 1, divisible by L
    out, tk = [0] * n, [1] + [0] * (n - 1)
    for k in range(1, n):
        tk = mul(tk, t, p, n)
        c = pow(k, -1, p) * (1 if k % 2 else p - 1) % p
        out = [(u + c * v) % p for u, v in zip(out, tk)]
    return out


def rank_mod(rows, p):
    rows = [r[:] for r in rows]
    rk = 0
    for col in range(len(rows[0])):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], -1, p)
        rows[rk] = [c * inv % p for c in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col]:
                f = rows[i][col]
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def main():
    pmax = int(sys.argv[1]) if len(sys.argv) > 1 else 160
    bad = []
    for p in primerange(5, pmax):
        rows = [log_row(a, p) for a in range(2, (p - 1) // 2 + 1)]
        rk = rank_mod(rows, p) if rows else 0
        need = (p - 3) // 2
        if rk < need:
            bad.append((p, need - rk))
        print(f"p={p:3d}: {need:2d} units, rank {rk:2d}  ->  "
              f"{'lemma holds for these units' if rk == need else 'LEMMA FAILS: a non-trivial unit is an integer mod p'}",
              flush=True)
    print("\nprimes where the unit lemma fails:", bad)


if __name__ == "__main__":
    main()
