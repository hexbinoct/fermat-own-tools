"""Reconstruction: how general is the lemma the descent rests on?

Lemma (exponent e, form a^2 + N b^2):
    if gcd(a, b) = 1 and a^2 + N b^2 = c^e, then (a, b) is the e-th power of a pair,
    where pairs multiply like numbers a + b*sqrt(-N).

For N = 3, e = 3 this is the heart of the cube case. Two readings are tested for each N:

  naive    exactly as stated.
  careful  with every repair a careful 17th/18th-century worker would add: N squarefree,
           c odd and prime to N, and pairs of half-integers allowed when N = 3 mod 4.

A failure of the careful reading is a genuine one: no bookkeeping fixes it.
Everything is integer arithmetic that can be repeated by hand.
"""
import sys
from math import gcd, isqrt


def iroot(n, e):
    r = round(n ** (1.0 / e))
    for c in (r - 1, r, r + 1):
        if c >= 0 and c ** e == n:
            return c
    return None


def squarefree(n):
    return all(n % (d * d) for d in range(2, isqrt(n) + 1))


def pair_pow(u, v, N, e):
    a, b = 1, 0
    for _ in range(e):
        a, b = a * u - N * b * v, a * v + b * u
    return a, b


def is_pair_power(a, b, N, e, c, halves):
    """is (+-a, +-b) = ((u, v)/d)^e, d = 1 (or 2 if halves)?  Necessarily u^2 + N v^2 = d^2 c."""
    for d in ((1, 2) if halves else (1,)):
        m = d * d * c
        for v in range(0, isqrt(m // N) + 1):
            u2 = m - N * v * v
            u = isqrt(u2)
            if u * u != u2:
                continue
            for su in (u, -u):
                A, B = pair_pow(su, v, N, e)
                if abs(A) == abs(a) * d ** e and abs(B) == abs(b) * d ** e:
                    return True
    return False


def first_counterexample(N, e, bound, careful):
    best = None
    halves = careful and N % 4 == 3
    for b in range(1, bound):
        for a in range(1, bound):
            if gcd(a, b) != 1:
                continue
            n = a * a + N * b * b
            c = iroot(n, e)
            if c is None or c == 1:
                continue
            if careful and gcd(c, 2 * N) != 1:
                continue
            if best is not None and n >= best[0]:
                continue
            if not is_pair_power(a, b, N, e, c, halves):
                best = (n, a, b, c)
    return best


def table(e, nmax, bound, careful):
    kind = "careful" if careful else "naive"
    print(f"\n== exponent {e}, {kind} reading, N <= {nmax}, search a, b < {bound} ==")
    fails, holds = [], []
    for N in range(1, nmax + 1):
        if careful and not squarefree(N):
            continue
        r = first_counterexample(N, e, bound, careful)
        if r:
            n, a, b, c = r
            fails.append(N)
            print(f"  N={N:3d}: {a}^2 + {N}*{b}^2 = {n} = {c}^{e}, and ({a}, {b}) is not an {e}-th power of a pair")
        else:
            holds.append(N)
    print(f"  FAILS for N in {fails}")
    print(f"  no failure found for N in {holds}")


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    table(3, 40, bound, careful=False)
    table(3, 40, bound, careful=True)
    table(5, 100, bound, careful=True)


if __name__ == "__main__":
    main()
