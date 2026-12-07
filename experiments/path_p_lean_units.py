"""Path P: the data blocks of Fermat/Zeta11/RealUnits.lean, printed in Lean syntax.

Everything printed is verified exactly here before it is printed.  The Lean file checks all of
it again; this script only saves retyping.  Blocks:

  1. the product of two quintuples (basis t_k = z^k + z^-k), as the five components;
  2. the product rule t_i t_j = t_(i+j) + t_(i-j), as fifteen lemmas;
  3. the four generators eta_2..eta_5 and their inverses;
  4. the identity of notes/UNITS11.md section 2.3 (constants checked on random quintuples and on
     the 25 basis pairs);
  5. `redTable`: the 20 reducing units s_i^(j), each with (sign, a, b, c, d) meaning
     s = (-1)^sign eta_2^a eta_3^b eta_4^c eta_5^d;
  6. `smallTable`: the 72 quintuples with 0 < T <= 16, in the same format;
  7. the facts behind the finite list: the 94 nonzero quintuples with T <= 22 have all components
     in [-2, 2]; they are the 72 of block 6, +-2, and 20 with component sum 0.

Run:  python3 experiments/path_p_lean_units.py      (about 2 s; needs numpy, as path_p_reduce)
"""
import itertools
import random

from path_p_real11 import ONE, ETA, ETA_INV, MT, T, add, mul, neg, norm, scal, t, tau, trace
from path_p_reduce import exponents_of, lattice_points
from path_p_real11 import unit_from_exponents

PAIRS = [
    ((0, 1, 0, 0, 0), (-3, 0, -3, -1, -2)),
    ((-1, 0, 0, 0, -1), (-3, 0, -3, -1, -2)),
    ((0, -1, 0, 0, -1), (-2, -3, -1, 0, -3)),
    ((1, 1, 0, 0, 1), (-2, -3, -1, 0, -3)),
]
KS = (6, 1, 23, 42)
M, M0 = 64000, 640
A = (495, 152, 9, 31, 53)


def signed(u):
    """u = (-1)^k eta^e  ->  (k, e_2, e_3, e_4, e_5), verified exactly."""
    e = exponents_of(u)
    assert e is not None, u
    w = unit_from_exponents(e)
    if w == u:
        return (0,) + e
    assert neg(w) == u
    return (1,) + e


def lean_r5(u):
    return "⟨" + ", ".join(str(v) for v in u) + "⟩"


def lean_entry(u):
    k, *e = signed(u)
    return f"({lean_r5(u)}, {'true' if k else 'false'}, " + ", ".join(str(v) for v in e) + ")"


def product_lines():
    out = []
    for m in range(5):
        s, first = "", True
        for i in range(5):
            for j in range(5):
                c = MT[i][j][m]
                if not c:
                    continue
                coef = f"{abs(c)} * " if abs(c) != 1 else ""
                term = f"{coef}x.x{i+1} * y.x{j+1}"
                if first:
                    s += ("-" if c < 0 else "") + term
                    first = False
                else:
                    s += (" - " if c < 0 else " + ") + term
        out.append(s)
    return out


def t_name(v):
    """a quintuple that is t_a + t_b or t_a + 2, in Lean."""
    for a in range(1, 6):
        for b in range(a, 6):
            if add(t(a), t(b)) == v:
                return f"t{a} + t{b}"
        if add(t(a), scal(2, ONE)) == v:
            return f"t{a} + 2"
    raise AssertionError(v)


def check_identity():
    random.seed(11)
    for _ in range(300):
        u = tuple(random.randint(-50, 50) for _ in range(5))
        y = tuple(random.randint(-50, 50) for _ in range(5))
        right = M0 * T(u) * T(y)
        for (s, v), k in zip(PAIRS, KS):
            for j in range(5):
                right += k * (T(mul(u, tau(s, j))) - T(u)) * T(mul(tau(v, j), y))
        for d in range(5):
            right += A[d] * T(mul(u, tau(y, d)))
        assert M * T(mul(u, y)) == right

    # bilinear form in (w, x) = (u^2, y^2), on the 25 basis pairs
    def rhs(w, x):
        r = M0 * trace(w) * trace(x)
        for (s, v), k in zip(PAIRS, KS):
            for j in range(5):
                sj, vj = tau(s, j), tau(v, j)
                r += k * trace(mul(add(mul(sj, sj), neg(ONE)), w)) * trace(mul(mul(vj, vj), x))
        for d in range(5):
            r += A[d] * trace(mul(w, tau(x, d)))
        return r

    for a in range(1, 6):
        for b in range(1, 6):
            assert M * trace(mul(t(a), t(b))) == rhs(t(a), t(b))


if __name__ == "__main__":
    print("-- 1. product, components 1..5")
    for ln in product_lines():
        print("   " + ln)

    print("\n-- 2. product rule")
    for i in range(1, 6):
        for j in range(i, 6):
            print(f"theorem t{i}_mul_t{j} : t{i} * t{j} = {t_name(mul(t(i), t(j)))} := by decide")

    print("\n-- 3. generators and inverses")
    for a in (2, 3, 4, 5):
        assert mul(ETA[a], ETA_INV[a]) == ONE
        print(f"   eta_{a} = {lean_r5(ETA[a])}   1/eta_{a} = {lean_r5(ETA_INV[a])}")
    print("   tau (x1, .., x5) = (" + ", ".join(f"x{k}" for k in tau((1, 2, 3, 4, 5))) + ")")

    print("\n-- 4. identity")
    check_identity()
    print(f"   {M} T(uy) = {M0} T(u)T(y) + sum k_i sum_j [T(u s_i^(j)) - T(u)] T(v_i^(j) y) "
          f"+ sum A_d T(u y^(d))")
    print(f"   k = {KS}, A = {A}: verified on 300 random pairs and on the 25 basis pairs")
    for i, (s, v) in enumerate(PAIRS, 1):
        print(f"   s{i} = {lean_r5(s)} = {signed(s)}, T = {T(s)};  v = {lean_r5(v)} = {signed(v)},"
              f" T = {T(v)}")
    print(f"   bound: T(u) T(1/u) <= {(5 * M - 5 * A[0]) // M0}")

    print("\n-- 5. redTable")
    for s, _ in PAIRS:
        for j in range(5):
            print(f"  {lean_entry(tau(s, j))},")

    print("\n-- 6. smallTable")
    pts16 = sorted((x for x in lattice_points(16) if any(x)), key=lambda x: (T(x), x))
    assert len(pts16) == 72 and all(norm(x) in (1, -1) for x in pts16)
    rows = [lean_entry(x) for x in pts16]
    for i in range(0, 72, 2):
        print("  " + ", ".join(rows[i:i + 2]) + ("," if i + 2 < 72 else ""))
    print("   largest exponent:", max(max(abs(v) for v in signed(x)[1:]) for x in pts16))

    print("\n-- 7. the finite list")
    box = [x for x in itertools.product(range(-4, 5), repeat=5) if any(x) and T(x) <= 22]
    assert len(box) == 94 and all(max(map(abs, x)) <= 2 for x in box)
    rest = [x for x in box if x not in set(pts16)]
    two = scal(2, ONE)
    assert sorted(rest) == sorted([two, neg(two)] + [x for x in box if sum(x) == 0])
    assert all(T(x) == 22 for x in box if sum(x) == 0)
    assert min(T(x) for x in box) == 5
    print(f"   {len(box)} nonzero quintuples with T <= 22, all components in [-2, 2];")
    print(f"   {len(pts16)} units in the table, +-2, and {len(rest) - 2} with component sum 0 "
          "(T = 22)")
