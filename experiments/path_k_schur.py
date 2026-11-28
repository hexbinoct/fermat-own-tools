"""Path K: how far is Schur's bound from the truth?

`Fermat/GermainPlan/Finite.lean` proves: for an odd exponent p, every restrictive prime q is at
most schurBound(p), where schurBound(0) = 1 and schurBound(n + 1) = (n + 1) schurBound(n) + 1.

This script puts three numbers side by side for p = 3, 5, 7, 11, 13:

  * schurBound(p)                         (proved in Lean)
  * (p-1)^2 (p-2)^2 + 6p - 2              (Dickson 1909; RECALLED, not proved in this project)
  * the largest restrictive prime found   (COMPUTED here, by brute force over all residues)

The brute force goes through every prime q up to a limit, not only q = 1 (mod p): q is
restrictive exactly when no two nonzero p-th powers r, s have r + s + 1 = 0 (mod q).
The limit is schurBound(p) where that is small enough (then the list is complete by the Lean
theorem), and Dickson's bound otherwise (then completeness rests on the recalled bound).
For 11 and 13 the search up to schurBound(p) itself is in path_k_complete11.py and
path_k_complete13.c.
"""
import sys

EXPONENTS = (3, 5, 7, 11, 13)
BRUTE_LIMIT = 20000


def schur_bound(n):
    s = 1
    for k in range(1, n + 1):
        s = k * s + 1
    return s


def dickson_bound(p):
    return (p - 1) ** 2 * (p - 2) ** 2 + 6 * p - 2


def primes_up_to(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    return [i for i in range(2, n + 1) if sieve[i]]


def restrictive(p, q):
    powers = {pow(x, p, q) for x in range(1, q)}
    return not any((-1 - r) % q in powers for r in powers)


def main():
    exponents = [int(a) for a in sys.argv[1:]] or EXPONENTS
    print("schurBound(n), n = 0..13:", [schur_bound(n) for n in range(14)])
    print()
    for p in exponents:
        s, d = schur_bound(p), dickson_bound(p)
        if s <= BRUTE_LIMIT:
            limit, basis = s, "complete by the Lean theorem"
        else:
            limit, basis = d, "complete only if Dickson's bound (recalled) is right"
        found = [q for q in primes_up_to(limit) if restrictive(p, q)]
        print(f"p = {p}")
        print(f"  schurBound(p)             = {s}")
        print(f"  Dickson's bound (recalled) = {d}")
        print(f"  restrictive primes <= {limit}: {found}")
        print(f"  largest = {found[-1]}; list {basis}")
        print(f"  schurBound / largest = {s / found[-1]:.3g}, Dickson / largest = {d / found[-1]:.3g}")
        print()


if __name__ == "__main__":
    main()
