"""Division with remainder for the numbers a + b z + c z^2 + d z^3 (z a fifth root of unity):
numerical checks behind Fermat/Zeta5/Euclid.lean.  Nothing here is a proof.

A point x of the grid (multiples of 1/m in [-1/2, 1/2]^4) stands for the remainder of a division
after scaling by n: x = (gamma - n kappa)/n.  Tr and Nm are the trace form and the norm:
    2 Tr(x) = 5 sum x_i^2 - (sum x_i)^2,      4 Nm = Tr^2 - 5 Q^2 <= Tr^2.
Division works as soon as Nm < 1, which follows from Tr < 2.

Questions:
 1. Does rounding each component to the nearest integer give Tr < 2?  (No: max 5/2.)
    Does it give Nm < 1?  (Yes on the grid: max 5/16.  But that is not what the Lean proof uses.)
 2. The two candidates of the Lean proof: r (nearest) and r' (remainder in (-1, 0]).
    Is min(Tr(r), Tr(r')) < 2 everywhere?  The proof gives <= 25/16.
 3. For comparison, the best of all nearby multiples (the true covering bound; expected Tr <= 1,
    Nm <= 1/4 for the trace form, and the true maximum of the smallest norm is smaller still).
"""
import itertools
import numpy as np


def PQ(x):
    a, b, c, d = x[..., 0], x[..., 1], x[..., 2], x[..., 3]
    P = a * a + b * b + c * c + d * d - (a * b + b * c + c * d)
    Q = (a * b + b * c + c * d) - (a * c + b * d + a * d)
    return P, Q


def Tr(x):
    P, Q = PQ(x)
    return 2 * P + Q


def Nm(x):
    P, Q = PQ(x)
    return P * P + P * Q - Q * Q


def main():
    m = 24
    g = np.arange(-m // 2, m // 2 + 1) / m          # [-1/2, 1/2], both ends
    X = np.stack(np.meshgrid(g, g, g, g, indexing="ij"), axis=-1).reshape(-1, 4)

    t, n = Tr(X), Nm(X)
    i, j = t.argmax(), n.argmax()
    print(f"grid step 1/{m}, {len(X)} points of [-1/2, 1/2]^4")
    print(f"1. nearest-integer rounding: max Tr = {t.max():.6f} at {X[i]}  (bound needed: < 2)")
    print(f"                             max Nm = {n.max():.6f} at {X[j]}  (needed: < 1)")

    Xp = np.where(X > 0, X - 1, X)                  # the remainder in (-1, 0]
    t2 = np.minimum(t, Tr(Xp))
    n2 = np.where(t <= Tr(Xp), n, Nm(Xp))
    i = t2.argmax()
    print(f"2. two candidates: max of min(Tr(r), Tr(r')) = {t2.max():.6f} at {X[i]}"
          f"  (proved: <= 25/16 = {25/16})")
    print(f"                   max Nm of the chosen candidate = {n2.max():.6f}"
          f"  (proved: <= 625/1024 = {625/1024:.6f})")
    print(f"                   max of Tr(r) + Tr(r') = {(t + Tr(Xp)).max():.6f}  (proved: <= 25/8)")

    shifts = np.array(list(itertools.product((-1, 0, 1), repeat=4)), dtype=float)
    best_t = np.full(len(X), np.inf)
    best_n = np.full(len(X), np.inf)
    for s in shifts:
        Y = X - s
        best_t = np.minimum(best_t, Tr(Y))
        best_n = np.minimum(best_n, Nm(Y))
    print(f"3. best of the 81 neighbours: max of min Tr = {best_t.max():.6f} (covering bound 1),"
          f" max of min Nm = {best_n.max():.6f}")


if __name__ == "__main__":
    main()
