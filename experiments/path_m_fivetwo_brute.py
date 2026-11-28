"""x^5 + y^5 = 2 z^5: brute-force check of the expected truth, and the local picture.

1. Search: all coprime (x, y) with |x|, |y| <= B. Is (x^5 + y^5)/2 a fifth power?
   Expected (classical, recalled): only x = y = +-1 and x = -y.
2. Modulo 25: which residues of 2^k admit x^5 + y^5 = 2^k z^5 with 5 not dividing z?
   (Decides which members of the family x^5 + y^5 = 2^k z^5 have a "first case" at all.)
3. Modulo 125 and 625: does a congruence alone force 25 | x - y when 5 does not divide z?
"""
from math import gcd

B = 3000


def iroot5(n):
    if n < 0:
        r = iroot5(-n)
        return None if r is None else -r
    r = round(n ** 0.2)
    for c in (r - 1, r, r + 1):
        if c >= 0 and c ** 5 == n:
            return c
    return None


def search():
    found = []
    p5 = {i: i ** 5 for i in range(-B, B + 1)}
    for x in range(1, B + 1, 2):          # x, y both odd in a coprime solution
        for y in range(-x, x + 1, 2):
            if gcd(x, abs(y)) != 1:
                continue
            s = p5[x] + p5[y]
            z = iroot5(s // 2)
            if z is not None:
                found.append((x, y, z))
    return found


def local25():
    H = sorted({pow(a, 5, 25) for a in range(25) if a % 5})
    print("fifth powers of units mod 25:", H)
    for k in range(5):
        A = pow(2, k, 25)
        sols = [(x, y, z) for x in range(25) for y in range(25) for z in range(25)
                if z % 5 and (x ** 5 + y ** 5 - A * z ** 5) % 25 == 0 and (x % 5 or y % 5)]
        diff = sorted({(x - y) % 5 for x, y, z in sols})
        print(f"  A = 2^{k}: solutions mod 25 with 5 !| z: {len(sols)};"
              f" residues of x - y mod 5: {diff}")


def local_higher(m):
    q = 5 ** m
    bad = 0
    tot = 0
    for x in range(q):
        if x % 5 == 0:
            continue
        x5 = pow(x, 5, q)
        for y in range(x % 5, q, 5):
            t = (x5 + pow(y, 5, q)) % q
            # is t = 2 z^5 for some unit z?
            tot += 1
    # cheaper: enumerate z
    fifth = {}
    for z in range(q):
        if z % 5:
            fifth.setdefault(2 * pow(z, 5, q) % q, z)
    ex = None
    for x in range(1, q):
        if x % 5 == 0:
            continue
        for y in range(q):
            if (x - y) % 5 or (x - y) % 25 == 0:
                continue
            if (pow(x, 5, q) + pow(y, 5, q)) % q in fifth:
                ex = (x, y, fifth[(pow(x, 5, q) + pow(y, 5, q)) % q])
                break
        if ex:
            break
    print(f"  mod 5^{m}: a solution with 5 || x - y, 5 !| z:", ex)


if __name__ == "__main__":
    print(f"1. coprime odd solutions with |y| <= x <= {B}:")
    for s in search():
        print("   ", s)
    print("2. the family x^5 + y^5 = 2^k z^5 modulo 25")
    local25()
    print("3. does a congruence force 25 | x - y ?")
    local_higher(3)
    local_higher(4)
