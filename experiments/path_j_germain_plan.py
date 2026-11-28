"""Path J: Sophie Germain's larger plan.

If a prime q has the property
    C1(p, q):  u^p + v^p + w^p = 0 (mod q)  forces  q | uvw,
then q divides xyz for EVERY integer solution of x^p + y^p + z^p = 0, in Case I and Case II
alike. Germain's plan: find infinitely many such q for one exponent p; then xyz is divisible by
infinitely many primes, so there is no solution at all.

This script lists every q <= bound with C1(p, q), for each small exponent p.

C1(p, q) fails as soon as two nonzero p-th powers mod q are consecutive (r and r + 1), and only
then. For q = n p + 1 the p-th powers are the n solutions of r^n = 1.
"""
import sys
from math import log10
from sympy import isprime, primitive_root


def c1(p, q):
    n = (q - 1) // p
    g = pow(primitive_root(q), p, q)
    powers, r = set(), 1
    for _ in range(n):
        powers.add(r)
        r = r * g % q
    return not any((r + 1) in powers for r in powers)


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        good, q = [], 2 * p + 1
        while q <= bound:
            if isprime(q) and c1(p, q):
                good.append(q)
            q += 2 * p
        prod = 1
        for q in good:
            prod *= q
        print(f"p={p:2d}: {len(good)} primes q <= {bound} with C1: {good}")
        print(f"       largest = {good[-1]}, product has {int(log10(prod)) + 1} digits")


if __name__ == "__main__":
    main()
