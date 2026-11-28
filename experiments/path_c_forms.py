"""Path C: descent through composition of binary quadratic forms.

For cubes the whole proof (Fermat/Euler) rests on one lemma:
    gcd(A, 3B) = 1 and A^2 + 3B^2 = w^3   ==>   A + B*sqrt(-3) = (s + t*sqrt(-3))^3.
Because 4(x^2 - xy + y^2) = (2x-y)^2 + 3y^2 has A, B LINEAR in x, y, this lemma hands back
x and y as explicit polynomials in s, t, and the descent closes.

Gauss: for every odd prime p,  4*Phi_p(x,y) = A^2 - p* B^2,  p* = (-1)^((p-1)/2) p.
Two questions decide whether the cube proof generalises:
  Q1. Is the lemma  "A^2 + p B^2 = w^p, coprime  ==>  A + B sqrt(-p) is a p-th power"  true?
  Q2. What are the degrees of A, B in x, y?

This script answers Q1 by exhaustive search for p = 3, 7, 11 and prints A, B for Q2.
"""
from math import gcd, isqrt
from sympy import symbols, sqrt, factor, cyclotomic_poly, expand, Poly, together, fraction

x = symbols("x")


def power_reps(p, w):
    """{(|A|,|B|)} with A + B sqrt(-p) = (s + t sqrt(-p))^p, s^2 + p t^2 = w."""
    out = set()
    for t in range(0, isqrt(w // p) + 1):
        s2 = w - p * t * t
        s = isqrt(s2)
        if s * s != s2:
            continue
        # (a + b r)^n with r^2 = -p
        a, b = 1, 0
        for _ in range(p):
            a, b = a * s - p * b * t, a * t + b * s
        out.add((abs(a), abs(b)))
    return out


def all_reps(p, n):
    """{(|A|,|B|)} with A^2 + p B^2 = n and gcd(A, pB) = 1."""
    out = set()
    for B in range(0, isqrt(n // p) + 1):
        A2 = n - p * B * B
        A = isqrt(A2)
        if A * A == A2 and gcd(A, p * B) == 1:
            out.add((A, B))
    return out


def q1(p, wmax):
    tested = bad = 0
    for w in range(3, wmax + 1, 2):
        if w % p == 0:
            continue
        reps = all_reps(p, w ** p)
        if not reps:
            continue
        tested += 1
        pw = {r for r in power_reps(p, w) if gcd(r[0], p * r[1]) == 1}
        if reps != pw:
            bad += 1
            print(f"   p={p} w={w}: representations {sorted(reps)} vs p-th powers {sorted(pw)}")
    print(f"p={p}: {tested} odd w <= {wmax} with a coprime representation of w^p; "
          f"{bad} not explained by composition")


def gauss_forms(p):
    ps = p if p % 4 == 1 else -p
    f = factor(cyclotomic_poly(p, x), extension=sqrt(ps))
    # f = F1 * F2 with F1,2 = (A -+ B sqrt(p*)) / 2
    F1 = f.args[0] if f.is_Mul else f
    for arg in (f.args if f.is_Mul else [f]):
        if arg.has(x):
            F1 = arg
            break
    F1 = expand(F1)
    r = sqrt(ps)
    Bpart = expand(F1.coeff(r)) if F1.has(r) else 0
    Apart = expand(F1 - Bpart * r)
    A, B = expand(2 * Apart), expand(2 * Bpart)
    assert expand(A**2 - ps * B**2 - 4 * cyclotomic_poly(p, x)) == 0
    return ps, A, B


def main():
    print("== Q1: is every coprime representation of a p-th power a p-th power under composition? ==")
    q1(3, 400)
    q1(7, 45)
    q1(11, 15)
    print("\n== Q2: 4*Phi_p(x) = A(x)^2 - p* B(x)^2 ==")
    for p in [3, 5, 7, 11, 13]:
        ps, A, B = gauss_forms(p)
        print(f"p={p:2d} (p*={ps:3d})  deg A = {Poly(A, x).degree()}, deg B = {Poly(B, x).degree()}")
        print(f"      A = {A}\n      B = {B}")


if __name__ == "__main__":
    main()
