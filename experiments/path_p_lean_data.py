"""Path P: the data blocks of Fermat/Zeta11/UnitsPlan.lean, printed in Lean syntax.

  * the product of two quintuples (basis t_k = z^k + z^-k);
  * the 20 reducing units s_ij = (substitution j applied to s_i), each with the exponents of its
    inverse as a product of eta_2..eta_5 and their inverses;
  * the 72 nonzero quintuples with T <= 16, each as (sign, exponents).

Exponent tuples are (k, a, b, c, d, a', b', c', d') and mean
    (-1)^k eta_2^a eta_3^b eta_4^c eta_5^d (1/eta_2)^a' (1/eta_3)^b' (1/eta_4)^c' (1/eta_5)^d'.
Everything printed is verified exactly here before printing.
"""
from path_p_real11 import (ONE, ETA, ETA_INV, MT, T, mul, neg, norm, power, tau,
                           unit_from_exponents)
from path_p_reduce import exponents_of, lattice_points


def ev(tup):
    k, a, b, c, d, a2, b2, c2, d2 = tup
    r = ONE
    for g, n in ((ETA[2], a), (ETA[3], b), (ETA[4], c), (ETA[5], d),
                 (ETA_INV[2], a2), (ETA_INV[3], b2), (ETA_INV[4], c2), (ETA_INV[5], d2)):
        r = mul(r, power(g, n))
    return neg(r) if k else r


def as_tuple(u):
    """u = +-eta^e  ->  (k, positive parts, negative parts)."""
    e = exponents_of(u)
    assert e is not None
    pos = tuple(max(v, 0) for v in e)
    ng = tuple(max(-v, 0) for v in e)
    for k in (0, 1):
        tup = (k,) + pos + ng
        if ev(tup) == u:
            return tup
    raise AssertionError


def lean_r5(u):
    return "⟨" + ", ".join(str(v) for v in u) + "⟩"


def lean_tup(tp):
    return "(" + ", ".join(str(v) for v in tp) + ")"


def product_text():
    lines = []
    for m in range(5):
        s = ""
        first = True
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
        lines.append(s)
    return lines


if __name__ == "__main__":
    print("-- product, components 1..5")
    for ln in product_text():
        print("   " + ln)
    print("\n-- generators and inverses")
    for a in (2, 3, 4, 5):
        assert mul(ETA[a], ETA_INV[a]) == ONE
        print(f"   eta_{a} = {lean_r5(ETA[a])}   1/eta_{a} = {lean_r5(ETA_INV[a])}")
    print("\n-- the 20 reducing units with the exponents of their inverses")
    S = [(0, 1, 0, 0, 0), (-1, 0, 0, 0, -1), (0, -1, 0, 0, -1), (1, 1, 0, 0, 1)]
    for i, s in enumerate(S, 1):
        for j in range(5):
            sj = tau(s, j)
            from path_p_real11 import inv_unit
            tp = as_tuple(inv_unit(sj))
            assert mul(sj, ev(tp)) == ONE
            name = f"s{i}"
            for _ in range(j):
                name = f"tau ({name})" if " " in name else f"tau {name}"
            print(f"   ({name}, {lean_tup(tp)}),      -- {lean_r5(sj)}")
    print("\n-- the 72 quintuples with 0 < T <= 16: all are units, as (sign, exponents)")
    pts = sorted((x for x in lattice_points(16) if any(x)), key=lambda x: (T(x), x))
    assert len(pts) == 72 and all(norm(x) in (1, -1) for x in pts)
    row = []
    for x in pts:
        tp = as_tuple(x)
        assert ev(tp) == x
        row.append(lean_tup(tp))
    for i in range(0, 72, 3):
        print("   " + ", ".join(row[i:i + 3]) + ",")
    print("   largest exponent:", max(max(as_tuple(x)[1:]) for x in pts))
