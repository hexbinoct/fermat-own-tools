"""Path A: can congruences alone forbid x^p + y^p + z^p = 0 ?

For a prime q with p | q-1 the p-th powers mod q form the subgroup H of order
(q-1)/p. A solution mod q with q not dividing xyz exists  <=>  H contains two
consecutive elements h, h+1  (divide through by -z^p; -1 is in H as |H| is even).
If p does not divide q-1 every residue is a p-th power and solutions are trivial
to find. So the only primes q that can obstruct are q = 2kp+1 with no consecutive
pair in H ("Germain primes for p").

Outputs
  1. for small p: the complete list of obstructing q below a bound -> it is finite
  2. for each p < PMAX: smallest auxiliary prime satisfying BOTH Germain conditions
       (C1) no consecutive p-th power residues mod q
       (C2) p itself is not a p-th power residue mod q
     which gives Case I of FLT for that p by a purely 17th-century argument.
  3. p-adic barrier: unit solutions mod p^n when p = 1 mod 6.
"""
import sys
from sympy import isprime, primerange, primitive_root


def subgroup(p, q):
    """p-th power residues mod q (q = 1 mod p), as a set."""
    g = primitive_root(q)
    gp = pow(g, p, q)
    H, h = set(), 1
    for _ in range((q - 1) // p):
        H.add(h)
        h = h * gp % q
    return H


def c1(p, q, H=None):
    H = H or subgroup(p, q)
    return not any((h + 1) in H for h in H)


def c2(p, q):
    return pow(p, (q - 1) // p, q) != 1


def obstructing_primes(p, bound):
    return [q for q in range(2 * p + 1, bound, 2 * p) if isprime(q) and c1(p, q)]


def smallest_aux(p, kmax):
    for k in range(1, kmax + 1):
        q = 2 * k * p + 1
        if isprime(q) and c2(p, q) and c1(p, q):
            return k, q
    return None


def main():
    pmax = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    print("== 1. primes q < 20000 modulo which x^p+y^p+z^p=0 forces q | xyz ==")
    for p in [3, 5, 7, 11, 13, 17, 19, 23]:
        print(f"p={p:2d}: {obstructing_primes(p, 20000)}")

    print(f"\n== 2. smallest Germain auxiliary prime q=2kp+1 for odd primes p < {pmax} ==")
    worst, missing, hist = (0, 0, 0), [], {}
    for p in primerange(3, pmax):
        r = smallest_aux(p, 2000)
        if r is None:
            missing.append(p)
            continue
        k, q = r
        hist[k] = hist.get(k, 0) + 1
        if k > worst[0]:
            worst = (k, p, q)
        if p < 100:
            print(f"  p={p:3d}  k={k:3d}  q={q}")
    print(f"primes with no auxiliary q (k<=2000): {missing}")
    print(f"largest k needed: k={worst[0]} at p={worst[1]} (q={worst[2]})")
    print("distribution of k:", dict(sorted(hist.items())))

    print("\n== 3. p-adic barrier: 1 + w + w^2 = 0 with w^p = w (mod p^n), p = 1 mod 6 ==")
    for p in [7, 13, 19, 31]:
        n = 6
        m = p ** n
        g = primitive_root(p)
        w = pow(g, (p - 1) // 3, p)
        for _ in range(n + 2):          # Teichmuller lift
            w = pow(w, p, m)
        s = (1 + pow(w, p, m) + pow(w * w % m, p, m)) % m
        print(f"  p={p}: w={w} mod {p}^{n},  1 + w^p + (w^2)^p mod p^{n} = {s}")


if __name__ == "__main__":
    main()
