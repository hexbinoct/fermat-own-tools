"""Does EVERY prime exponent have a Germain auxiliary prime? Search p < PMAX.

For q = 2kp+1 the p-th powers mod q are the 2k-th roots of unity, so
  C1: no h with h^(2k) = 1 and (h+1)^(2k) = 1   (mod q)
  C2: p^(2k) != 1                                (mod q)
The roots of unity are generated from one element of order 2k, so each test costs O(k).
"""
import sys
from sympy import isprime, primerange


def root_of_unity_group(q, n):
    """all n-th roots of unity mod prime q (n | q-1)."""
    e = (q - 1) // n
    g = 2
    while True:
        h = pow(g, e, q)
        # h generates the group iff its order is exactly n
        if all(pow(h, n // r, q) != 1 for r in prime_factors(n)):
            break
        g += 1
    out, cur = [], 1
    for _ in range(n):
        out.append(cur)
        cur = cur * h % q
    return out


_pf = {}


def prime_factors(n):
    if n not in _pf:
        m, fs, d = n, [], 2
        while d * d <= m:
            if m % d == 0:
                fs.append(d)
                while m % d == 0:
                    m //= d
            d += 1
        if m > 1:
            fs.append(m)
        _pf[n] = fs
    return _pf[n]


def aux(p, kmax=5000):
    for k in range(1, kmax + 1):
        if k % 3 == 0:          # cube roots of unity give 1 + w + w^2 = 0: C1 always fails
            continue
        q = 2 * k * p + 1
        if not isprime(q) or pow(p, 2 * k, q) == 1:
            continue
        H = set(root_of_unity_group(q, 2 * k))
        if not any((h + 1) % q in H for h in H):
            return k, q
    return None


def main():
    pmax = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
    worst, missing, n = (0, 0, 0), [], 0
    for p in primerange(3, pmax):
        r = aux(p)
        n += 1
        if r is None:
            missing.append(p)
        elif r[0] > worst[0]:
            worst = (r[0], p, r[1])
            print(f"new record k={r[0]} at p={p} (q={r[1]})", flush=True)
    print(f"checked {n} odd primes below {pmax}")
    print(f"exponents with NO auxiliary prime found (k<=5000): {missing}")
    print(f"largest k needed: {worst}")


if __name__ == "__main__":
    main()
