"""Path H, closing the gap: at an exceptional prime p, exhibit a unit E with

  (1) E is congruent to an ordinary integer modulo p            (checked by multiplying it out)
  (2) E is NOT a p-th power of any element of Z[z], z^p = 1     (checked by a witness prime)

Witness for (2): take a prime q = 1 mod p and an element w of order p modulo q. Sending z -> w
is a ring homomorphism Z[z] -> F_q. If E = h^p in Z[z], then E(w) = h(w)^p is a p-th power in
F_q, i.e. E(w)^((q-1)/p) = 1. One q where this power is not 1 proves E is not a p-th power -
of anything, not just of the explicit units.

Controls: the same test applied to a genuine p-th power must give 1 for every q.
"""
import sys
from sympy import isprime
from path_h_unit_lemma import mul, power, log_row


def eps_poly(a, p):
    """e_a = z^((1-a)/2) (1 + z + ... + z^(a-1)) in F_p[L]/(L^(p-1)), z = 1 - L."""
    n = p - 1
    zeta = [1, p - 1] + [0] * (n - 2)
    j = (1 - a) * pow(2, -1, p) % p
    s, zi = [0] * n, [1] + [0] * (n - 1)
    for _ in range(a):
        s = [(u + v) % p for u, v in zip(s, zi)]
        zi = mul(zi, zeta, p, n)
    return mul(power(zeta, j, p, n), s, p, n)


def left_kernel(rows, p):
    """all k (basis) with sum k_i * rows[i] = 0 mod p."""
    m = len(rows)
    aug = [r[:] + [1 if i == j else 0 for j in range(m)] for i, r in enumerate(rows)]
    ncol = len(rows[0])
    rk = 0
    for col in range(ncol):
        piv = next((i for i in range(rk, m) if aug[i][col]), None)
        if piv is None:
            continue
        aug[rk], aug[piv] = aug[piv], aug[rk]
        inv = pow(aug[rk][col], -1, p)
        aug[rk] = [c * inv % p for c in aug[rk]]
        for i in range(m):
            if i != rk and aug[i][col]:
                f = aug[i][col]
                aug[i] = [(x - f * y) % p for x, y in zip(aug[i], aug[rk])]
        rk += 1
    return [aug[i][ncol:] for i in range(rk, m)]


def eps_at(a, w, p, q):
    j = (1 - a) * pow(2, -1, p) % p
    return pow(w, j, q) * (1 - pow(w, a, q)) * pow(1 - w, -1, q) % q


def E_at(k, w, p, q):
    v = 1
    for a, e in zip(range(2, (p - 1) // 2 + 1), k):
        v = v * pow(eps_at(a, w, p, q), e, q) % q
    return v


def order_p_element(p, q):
    g = 2
    while True:
        w = pow(g, (q - 1) // p, q)
        if w != 1:
            return w
        g += 1


def certify(p, nprimes=60):
    units = list(range(2, (p - 1) // 2 + 1))
    rows = [log_row(a, p) for a in units]
    ker = left_kernel(rows, p)
    print(f"\n===== p = {p}: {len(ker)} exceptional unit(s) =====")
    for k in ker:
        print("exponents k_a for a = 2..%d:" % units[-1], k)
        # (1) multiply out modulo p
        n = p - 1
        E = [1] + [0] * (n - 1)
        for a, e in zip(units, k):
            if e:
                E = mul(E, power(eps_poly(a, p), e, p, n), p, n)
        const = all(c == 0 for c in E[1:])
        print(f"(1) E modulo {p}: constant term {E[0]}, all other {n-1} coefficients zero: {const}")
        # (2) witness primes
        qs, q = [], 2 * p + 1
        while len(qs) < nprimes:
            if isprime(q):
                qs.append(q)
            q += 2 * p
        not_power, control_ok = [], True
        for q in qs:
            w = order_p_element(p, q)
            if pow(E_at(k, w, p, q), (q - 1) // p, q) != 1:
                not_power.append(q)
            # control: E^p must always pass
            kp = [e * p for e in k]
            if pow(E_at(kp, w, p, q), (q - 1) // p, q) != 1:
                control_ok = False
        print(f"(2) among the first {nprimes} primes q = 1 mod {p}: E is NOT a {p}-th power "
              f"modulo {len(not_power)} of them; first witnesses q = {not_power[:6]}")
        print(f"    control (E^{p} passes at every q): {control_ok}")
        print("    VERDICT:", "E is an integer mod p and is not a p-th power -> the unit lemma is FALSE"
              if const and not_power and control_ok else "inconclusive")


if __name__ == "__main__":
    for p in ([int(a) for a in sys.argv[1:]] or [37, 59, 67]):
        certify(p)
