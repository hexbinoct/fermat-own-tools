"""Path B: what the factorisation x^p + y^p = (x+y) * Phi(x,y) gives, pushed as far as it goes.

Setting: x^p + y^p + z^p = 0, pairwise coprime, p odd prime, p does not divide xyz (Case I).
Barlow-Abel:  y+z = a^p, z+x = b^p, x+y = c^p,  x = -a*al, y = -b*be, z = -c*ga.
Put s = x+y+z.  Then  a^p + b^p + c^p = 2s  and  abc | s.

Cauchy identity:  s^p - x^p - y^p - z^p = p (x+y)(y+z)(z+x) Q_p(x,y,z).
On a solution the left side is s^p, so with s = abc*k:      k^p = p * Q_p(x,y,z).
Hence p | k and p^(p-1) | Q_p(x,y,z).

This script
  1. prints Q_p for small p (sympy), confirming Q_3 = 1  => Case I for p=3 at once
  2. reduces "p | Q_p" to a root of the Cauchy-Mirimanoff polynomial
         E_p(t) = ((t+1)^p - t^p - 1) / (p t (t+1))   mod p
     and lists for which p < PMAX it has NO root mod p (Case I then follows mod p^2 alone)
  3. searches for 'level-1 pseudo-solutions': pairwise coprime (a,b,c) with
         2abc | a^p + b^p + c^p
     i.e. triples that pass every necessary condition visible before one asks the
     cofactors al, be, ga to be p-th powers. Their abundance shows the descent
     (x,y,z) -> (a,b,c) does not close on its own.
"""
import sys
from math import gcd
from sympy import symbols, factor, expand, cancel, primerange, Poly, GF

x, y, z, t = symbols("x y z t")


def cauchy_Q(p):
    s = x + y + z
    return cancel(expand(s**p - x**p - y**p - z**p) / (p * (x + y) * (y + z) * (z + x)))


def mirimanoff_roots(p):
    """roots mod p of E_p(t); computed without big polynomials:
       (t+1)^p - t^p - 1 = 0 mod p^2  with t != 0, -1 mod p."""
    m = p * p
    return [u for u in range(1, p - 1) if (pow(u + 1, p, m) - pow(u, p, m) - 1) % m == 0]


def main():
    pmax = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    print("== 1. Cauchy cofactor Q_p ==")
    for p in [3, 5, 7]:
        print(f"p={p}: Q = {factor(cauchy_Q(p))}")
    print("p=11: E_11(t) =", factor(cancel(expand((t + 1)**11 - t**11 - 1) / (11 * t * (t + 1)))))

    print(f"\n== 2. Case I settled by the mod p^2 argument alone (E_p has no root mod p), p < {pmax} ==")
    ok, bad = [], []
    for p in primerange(3, pmax):
        r = mirimanoff_roots(p)
        (bad if r else ok).append(p)
    print("settled   :", ok)
    print("NOT settled:", bad)
    print("not settled and p = 5 mod 6:", [p for p in bad if p % 6 == 5])

    print("\n== 3. level-1 pseudo-solutions: pairwise coprime, 2abc | a^p+b^p+c^p ==")
    for p in [3, 5, 7]:
        found = []
        B = 60
        for a in range(1, B):
            for b in range(-B, B):
                if b == 0 or gcd(a, b) != 1:
                    continue
                for c in range(b + 1, B):
                    if c == 0 or gcd(a, c) != 1 or gcd(b, c) != 1:
                        continue
                    if abs(a) == 1 and abs(b) == 1 or abs(a) == 1 and abs(c) == 1 or abs(b) == 1 and abs(c) == 1:
                        continue
                    n = a**p + b**p + c**p
                    if n != 0 and n % (2 * a * b * c) == 0:
                        found.append((a, b, c))
        print(f"p={p}: {len(found)} triples with |.|<{B}; first few: {found[:8]}")


if __name__ == "__main__":
    main()
