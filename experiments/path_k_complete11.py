"""Path K: the complete list of restrictive primes for exponent 11, by computation.

`Fermat/GermainPlan/Finite.lean` proves that every restrictive prime for an odd exponent p is at
most schurBound(p); for p = 11 that is 108,505,112. This script goes through EVERY prime q up to
that bound and decides whether it is restrictive. With the Lean bound, the result no longer
rests on Dickson's bound (which is recalled, not proved, in this project).

What is checked, for an odd prime p:

  * q = 2 is restrictive (parity), and a prime q > 2 with q != 1 (mod p) is not: every residue
    is a p-th power, and 1 + 1 + (q - 2) = 0. Both are Lean theorems (`restrictive_two`,
    `not_restrictive_of_coprime`), so these q are not visited.
  * For a prime q = 1 (mod 2p), put n = (q - 1) / p. A nonzero residue r is a p-th power exactly
    when r^n = 1 (mod q). q is NOT restrictive exactly when two consecutive residues h, h + 1
    are both p-th powers (then a^p + 1 = b^p). The script tries h = 1, 2, 3, ... and stops at
    the first such pair, the witness. If h runs through all residues without a pair, q is
    restrictive.

The primes are found with a sieve over the progression q = 2p j + 1, in segments, two processes.

usage: python experiments/path_k_complete11.py [p] [bound]     (defaults: 11, schurBound(p))
"""
import sys
import time
from math import isqrt
from multiprocessing import Pool

SEGMENT = 1 << 17  # values of j per segment
PROCESSES = 2
ALREADY = 200000  # entry 13 of the journal covered q up to here


def schur_bound(n):
    s = 1
    for k in range(1, n + 1):
        s = k * s + 1
    return s


def small_primes(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    return [i for i in range(2, n + 1) if sieve[i]]


def primes_in_progression(m, j_lo, j_hi, sieving_primes):
    """Primes q = m j + 1 with j_lo <= j < j_hi."""
    size = j_hi - j_lo
    flags = bytearray([1]) * size
    for r in sieving_primes:
        if m % r == 0:
            continue
        j0 = (-pow(m, -1, r)) % r  # m j0 + 1 = 0 (mod r)
        start = j0 + ((j_lo - j0 + r - 1) // r) * r
        if m * start + 1 == r:
            start += r
        if start < j_hi:
            flags[start - j_lo :: r] = bytearray(len(flags[start - j_lo :: r]))
    return [m * (j_lo + i) + 1 for i in range(size) if flags[i]]


def first_pair(p, q):
    """Least h >= 1 with h and h + 1 both p-th powers modulo q, or None if there is none."""
    n = (q - 1) // p
    prev = True  # 1 is a p-th power
    for r in range(2, q):
        cur = pow(r, n, q) == 1
        if prev and cur:
            return r - 1
        prev = cur
    return None


def work(args):
    p, j_lo, j_hi, sieving_primes = args
    count = count_new = total = 0
    hardest = (0, 0)  # (h, q)
    restrictive = []
    for q in primes_in_progression(2 * p, j_lo, j_hi, sieving_primes):
        count += 1
        if q > ALREADY:
            count_new += 1
        h = first_pair(p, q)
        if h is None:
            restrictive.append(q)
        else:
            total += h
            if h > hardest[0]:
                hardest = (h, q)
    return count, count_new, total, hardest, restrictive


def main():
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    bound = int(sys.argv[2]) if len(sys.argv) > 2 else schur_bound(p)
    t0 = time.time()
    m = 2 * p
    j_max = (bound - 1) // m  # q = m j + 1 <= bound
    sieving_primes = small_primes(isqrt(bound) + 1)
    jobs = [
        (p, j, min(j + SEGMENT, j_max + 1), sieving_primes)
        for j in range(1, j_max + 1, SEGMENT)
    ]
    count = count_new = total = 0
    hardest = (0, 0)
    restrictive = []
    with Pool(PROCESSES) as pool:
        for c, cn, t, hard, res in pool.imap(work, jobs):
            count += c
            count_new += cn
            total += t
            hardest = max(hardest, hard)
            restrictive += res
    h, q = hardest
    n = (q - 1) // p
    assert pow(h, n, q) == 1 and pow(h + 1, n, q) == 1
    print(f"exponent p = {p}, all primes q = 1 (mod {m}) with q <= {bound}")
    print(f"  primes checked: {count}  (of which above {ALREADY}: {count_new})")
    print(f"  restrictive (no two consecutive {p}-th powers): {restrictive}")
    print(f"  not restrictive, with a witness: {count - len(restrictive)}")
    print(f"  hardest: q = {q}, first pair at h = {h} ({h} residues tried)")
    print(f"  mean h over the non-restrictive primes: {total / (count - len(restrictive)):.1f}")
    print(f"  complete list for p = {p}, with the prime 2: {[2] + restrictive}")
    print(f"  time: {time.time() - t0:.0f} s, {PROCESSES} processes")


if __name__ == "__main__":
    main()
