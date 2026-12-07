#!/usr/bin/env python3
"""Generate `Fermat/Zeta11/{Basic,Conj,Norm,Amgm,Lambda}.lean`: numbers with ten whole-number
components.

    python3 tools/gen_zeta11_basic.py            # writes the five files
    python3 tools/gen_zeta11_basic.py --check    # self-tests of the generated formulas only

The file has two kinds of content.

* Mechanical formulas in ten components, which nobody should type by hand: the product of two
  numbers, the nine maps `ζ ↦ ζ^k` and the table of their compositions, the cross terms of a
  square, the unit in `11 = λ¹⁰ · unit`.  They are computed here (plain Python integers, an
  11-term cyclic convolution reduced by `1 + ζ + … + ζ¹⁰ = 0`) and printed as Lean text.
* The mathematics (norm, positivity, Frobenius modulo 2, the inequality between norm and trace
  form, the number `λ`).  That part is written by hand in the template below; the generator only
  fills in lists of component names.

Change this script, not the output.
"""
import itertools
import os
import sys

P = 11
N = 10
F = [f"a{i}" for i in range(N)]

# ---------------------------------------------------------------------------------------------
# arithmetic on ten-component numbers (lists of ten integers), for self-tests and constants


def red(c):
    """11 cyclic coordinates -> 10 components."""
    return [c[k] - c[10] for k in range(N)]


def mul(x, y):
    c = [0] * P
    for i in range(N):
        for j in range(N):
            c[(i + j) % P] += x[i] * y[j]
    return red(c)


def sig(k, x):
    c = [0] * P
    for i in range(N):
        c[(i * k) % P] += x[i]
    return red(c)


def power(x, n):
    r = [1] + [0] * 9
    for _ in range(n):
        r = mul(r, x)
    return r


ONE = [1] + [0] * 9
ZETA = [0, 1] + [0] * 8
LAM = [1, -1] + [0] * 8

# ---------------------------------------------------------------------------------------------
# Lean text of the formulas


def join_terms(terms):
    """terms: list of (sign, text)."""
    s = ""
    for n, (sg, t) in enumerate(terms):
        if n == 0:
            s += ("-" if sg < 0 else "") + t
        else:
            s += (" - " if sg < 0 else " + ") + t
    return s if s else "0"


def mul_comp(k, x="x", y="y"):
    """Component k of the product: sum over i of x_i * (y_{k-i} - y_{10-i}), indices mod 11,
    with the eleventh component of y equal to 0."""
    terms = []
    for i in range(N):
        j1 = (k - i) % P
        j2 = (10 - i) % P
        if j1 == 10:
            terms.append((-1, f"{x}.a{i} * {y}.a{j2}"))
        elif j2 == 10:
            terms.append((1, f"{x}.a{i} * {y}.a{j1}"))
        else:
            terms.append((1, f"{x}.a{i} * ({y}.a{j1} - {y}.a{j2})"))
    return join_terms(terms)


def sig_comp(k, i, x="x"):
    """Component i of sigma_k x: x_{i/k} - x_{10/k} (indices mod 11, eleventh component 0)."""
    kinv = pow(k, -1, P)
    j1 = (i * kinv) % P
    j2 = (10 * kinv) % P
    if j1 == 10:
        return f"-{x}.a{j2}"
    return f"{x}.a{j1} - {x}.a{j2}"


def sig_name(k):
    k %= P
    return "conj" if k == 10 else f"sig{k}"


def cross_comp(k, x="x"):
    """Component k of (x^2 - sum a_i^2 zeta^(2i)) / 2."""
    pos = [(i, j) for i in range(N) for j in range(i + 1, N) if (i + j) % P == k]
    neg = [(i, j) for i in range(N) for j in range(i + 1, N) if (i + j) % P == 10]
    terms = [(1, f"{x}.a{i} * {x}.a{j}") for i, j in pos]
    terms += [(-1, f"{x}.a{i} * {x}.a{j}") for i, j in neg]
    return join_terms(terms)


def lit(v):
    return "⟨" + ", ".join(str(t) for t in v) + "⟩"


def wrap(items, indent, width=100, sep=", "):
    """Join items with sep, breaking lines at `width`, continuation lines indented."""
    lines = []
    cur = " " * indent
    for n, it in enumerate(items):
        piece = it + (sep if n + 1 < len(items) else "")
        if len(cur) + len(piece.rstrip()) > width and cur.strip():
            lines.append(cur.rstrip())
            cur = " " * indent
        cur += piece
    lines.append(cur.rstrip())
    return "\n".join(lines).lstrip()


def wrap_expr(text, indent, width=100):
    """Break a long ` + `/` - ` expression into lines."""
    toks = text.split(" ")
    lines = []
    cur = " " * indent
    i = 0
    # keep "x * (y - z)" groups intact: only break before a top-level + or -
    depth = 0
    chunks = []
    buf = []
    for t in toks:
        if t in ("+", "-") and depth == 0 and buf:
            chunks.append(" ".join(buf))
            buf = [t]
        else:
            buf.append(t)
        depth += t.count("(") - t.count(")")
    chunks.append(" ".join(buf))
    for c in chunks:
        if len(cur) + len(c) + 1 > width and cur.strip():
            lines.append(cur.rstrip())
            cur = " " * (indent + 2)
        cur += c + " "
    lines.append(cur.rstrip())
    return "\n".join(lines).lstrip()


# ---------------------------------------------------------------------------------------------
# the inequality between the arithmetic and the geometric mean of five numbers
#
# 24·((a+b+c+d+e)^5 − 3125·abcde) = Σ over the ten pairs {i,j} of (y_i − y_j)^2 · P(y_i, y_j; rest)
# with P a cubic with non-negative coefficients (found by a small linear programme; the script
# was not kept, `amgm_check` below verifies the result).

AMGM_COEFFS = dict(c3=6, c21=132, c11=362, r3=122, r21=361, r111=3605)


def amgm_check():
    from collections import defaultdict

    def padd(p, q, c=1):
        r = defaultdict(int, p)
        for k, v in q.items():
            r[k] += c * v
        return {k: v for k, v in r.items() if v}

    def pmul(p, q):
        r = defaultdict(int)
        for k1, v1 in p.items():
            for k2, v2 in q.items():
                r[tuple(a + b for a, b in zip(k1, k2))] += v1 * v2
        return {k: v for k, v in r.items() if v}

    def var(i):
        e = [0] * 5
        e[i] = 1
        return {tuple(e): 1}

    def const(c):
        return {(0,) * 5: c}

    def ppow(p, n):
        r = const(1)
        for _ in range(n):
            r = pmul(r, p)
        return r

    def Pcub(a, b, c, d, e):
        C = AMGM_COEFFS
        t = {}
        t = padd(t, padd(ppow(a, 3), ppow(b, 3)), C["c3"])
        t = padd(t, padd(pmul(ppow(a, 2), b), pmul(a, ppow(b, 2))), C["c21"])
        t = padd(t, pmul(pmul(a, b), padd(padd(c, d), e)), C["c11"])
        t = padd(t, padd(padd(ppow(c, 3), ppow(d, 3)), ppow(e, 3)), C["r3"])
        s = {}
        for u, v in itertools.permutations([c, d, e], 2):
            s = padd(s, pmul(ppow(u, 2), v))
        t = padd(t, s, C["r21"])
        t = padd(t, pmul(pmul(c, d), e), C["r111"] + 1)
        return t

    y = [var(i) for i in range(5)]
    s = {}
    for v in y:
        s = padd(s, v)
    prod = const(1)
    for v in y:
        prod = pmul(prod, v)
    lhs = padd(ppow(s, 5), prod, -3125)
    lhs = pmul(const(24), lhs)
    rhs = {}
    for i, j in itertools.combinations(range(5), 2):
        rest = [y[k] for k in range(5) if k not in (i, j)]
        d = padd(y[i], y[j], -1)
        rhs = padd(rhs, pmul(pmul(d, d), Pcub(y[i], y[j], *rest)))
    assert lhs == rhs, "AM-GM certificate is wrong"


# ---------------------------------------------------------------------------------------------
# self-tests of the formulas against a direct computation


def self_test():
    import random

    random.seed(1)
    for _ in range(20):
        x = [random.randint(-9, 9) for _ in range(N)]
        y = [random.randint(-9, 9) for _ in range(N)]
        env = {"x": type("X", (), {f"a{i}": x[i] for i in range(N)}),
               "y": type("Y", (), {f"a{i}": y[i] for i in range(N)})}
        assert [eval(mul_comp(k), env) for k in range(N)] == mul(x, y)
        for k in range(2, 11):
            assert [eval(sig_comp(k, i), env) for i in range(N)] == sig(k, x)
        sq = mul(x, x)
        s2 = sig(2, [t * t for t in x])
        cr = [eval(cross_comp(k), env) for k in range(N)]
        assert sq == [s2[k] + 2 * cr[k] for k in range(N)]
    assert power(ZETA, 11) == ONE
    assert mul(power(LAM, 10), LAM10_INV) == [11] + [0] * 9
    assert power(LAM, 10) == [11 * t for t in LAM10_UNIT]
    assert mul(LAM10_UNIT, LAM10_INV) == ONE
    amgm_check()


# 11 = lam^10 * LAM10_INV,  lam^10 = 11 * LAM10_UNIT
def _units():
    # prod_{k=2..10} (1 + zeta + ... + zeta^(k-1)) = 11 / lam^10
    u = ONE
    for k in range(2, 11):
        g = [1 if i < k else 0 for i in range(N)]
        u = mul(u, g)
    l10 = power(LAM, 10)
    assert all(t % 11 == 0 for t in l10)
    return u, [t // 11 for t in l10]


LAM10_INV, LAM10_UNIT = _units()

# ---------------------------------------------------------------------------------------------
# the Lean file


def comp_names(prefixes):
    return [f"{p}_{f}" for p in prefixes for f in F]


def section_arith():
    o = []
    o.append("/-- A number `a₀ + a₁ζ + … + a₉ζ⁹`: ten integers. -/")
    o.append("@[ext]\nstructure Z11 where")
    o += [f"  {f} : ℤ" for f in F]
    o.append("deriving DecidableEq\n\nnamespace Z11\n")
    zeros = ", ".join("0" for _ in F)
    tail = ", ".join("0" for _ in F[1:])
    o.append(f"instance : Zero Z11 := ⟨⟨{zeros}⟩⟩")
    o.append(f"instance : One Z11 := ⟨⟨1, {tail}⟩⟩")
    o.append("instance : Add Z11 := ⟨fun x y =>\n  ⟨" +
             wrap([f"x.{f} + y.{f}" for f in F], 3) + "⟩⟩")
    o.append("instance : Neg Z11 := ⟨fun x => ⟨" + ", ".join(f"-x.{f}" for f in F) + "⟩⟩")
    o.append("instance : Sub Z11 := ⟨fun x y =>\n  ⟨" +
             wrap([f"x.{f} - y.{f}" for f in F], 3) + "⟩⟩")
    o.append("")
    o.append("/-- The product, from `ζ¹⁰ = −1 − ζ − … − ζ⁹` (so `ζ¹¹ = 1`). Component `k` is\n"
             "`Σᵢ xᵢ·(y₍ₖ₋ᵢ₎ − y₍₁₀₋ᵢ₎)`, indices modulo 11, with `y₁₀ = 0`: the cyclic product of two\n"
             "rows of eleven, reduced by `1 + ζ + … + ζ¹⁰ = 0`. -/")
    o.append("instance : Mul Z11 := ⟨fun x y =>\n  ⟨" +
             ",\n   ".join(wrap_expr(mul_comp(k), 3) for k in range(N)) + "⟩⟩")
    o.append("")
    o.append(f"instance : NatCast Z11 := ⟨fun n => ⟨n, {tail}⟩⟩")
    o.append(f"instance : IntCast Z11 := ⟨fun n => ⟨n, {tail}⟩⟩")
    o.append("")
    for i, f in enumerate(F):
        o.append(f"theorem zero_{f} : (0 : Z11).{f} = 0 := rfl")
    for i, f in enumerate(F):
        o.append(f"theorem one_{f} : (1 : Z11).{f} = {1 if i == 0 else 0} := rfl")
    for i, f in enumerate(F):
        o.append(f"theorem add_{f} (x y : Z11) : (x + y).{f} = x.{f} + y.{f} := rfl")
    for i, f in enumerate(F):
        o.append(f"theorem neg_{f} (x : Z11) : (-x).{f} = -x.{f} := rfl")
    for i, f in enumerate(F):
        o.append(f"theorem sub_{f} (x y : Z11) : (x - y).{f} = x.{f} - y.{f} := rfl")
    for i, f in enumerate(F):
        o.append(f"theorem mul_{f} (x y : Z11) :\n    (x * y).{f} =\n      " +
                 wrap_expr(mul_comp(i), 6) + " := rfl")
    for i, f in enumerate(F):
        o.append(f"theorem natCast_{f} (n : ℕ) : (n : Z11).{f} = {'n' if i == 0 else 0} := rfl")
    for i, f in enumerate(F):
        o.append(f"theorem intCast_{f} (n : ℤ) : (n : Z11).{f} = {'n' if i == 0 else 0} := rfl")
    return "\n".join(o)


BASE = ["zero", "one", "add", "neg", "sub", "mul", "natCast", "intCast"]


def section_sig():
    o = []
    for k in [2, 4, 8, 5, 10, 9, 7, 3, 6]:
        nm = sig_name(k)
        if k == 10:
            o.append("/-- `conj = σ₁₀ : ζ ↦ ζ¹⁰ = ζ⁻¹`. Read with complex numbers, this is complex "
                     "conjugation. -/")
        else:
            o.append(f"/-- `σ_{k} : ζ ↦ ζ^{k}`. -/")
        o.append(f"def {nm} : Z11 →+* Z11 where")
        o.append("  toFun x :=\n    ⟨" + wrap([sig_comp(k, i) for i in range(N)], 5) + "⟩")
        o.append("  map_one' := by decide +kernel\n  map_zero' := by decide +kernel")
        o.append("  map_add' x y := by z11\n  map_mul' x y := by z11\n")
    for k in [2, 4, 8, 5, 10, 9, 7, 3, 6]:
        nm = sig_name(k)
        for i, f in enumerate(F):
            o.append(f"theorem {nm}_{f} (x : Z11) : ({nm} x).{f} = {sig_comp(k, i)} := rfl")
    return "\n".join(o)


SIGS = [sig_name(k) for k in [2, 4, 8, 5, 10, 9, 7, 3, 6]]


def section_table():
    o = []
    for j in range(2, 11):
        for k in range(2, 11):
            m = (j * k) % P
            rhs = "x" if m == 1 else f"{sig_name(m)} x"
            o.append(f"@[simp] theorem {sig_name(j)}_{sig_name(k)} (x : Z11) : "
                     f"{sig_name(j)} ({sig_name(k)} x) = {rhs} := by z11_sig")
    o.append("")
    for k in range(2, 11):
        o.append(f"theorem {sig_name(k)}_ζ : {sig_name(k)} ζ = ζ ^ {k} := by decide +kernel")
    o.append("")
    for k in range(2, 11):
        nm = sig_name(k)
        inv = sig_name(pow(k, -1, P))
        o.append(f"theorem {nm}_eq_zero {{x : Z11}} : {nm} x = 0 ↔ x = 0 :=\n"
                 f"  ⟨fun h => by have h' := congrArg {inv} h; simpa using h', "
                 f"fun h => by rw [h, map_zero]⟩")
    return "\n".join(o)


def section_nm_sig():
    o = []
    for k in range(2, 11):
        nm = sig_name(k)
        o.append(f"theorem Nm_{nm} (x : Z11) : Nm ({nm} x) = Nm x :=\n"
                 f"  intCast_inj.mp (by rw [← mul_adj, ← mul_adj]; simp only [adj, sig2_{nm}, "
                 f"sig4_{nm}, sig8_{nm},\n    sig5_{nm}, conj_{nm}, sig9_{nm}, sig7_{nm}, "
                 f"sig3_{nm}, sig6_{nm}]; ring)")
    return "\n".join(o)


def fill(template):
    rep = {}
    rep["ARITH"] = section_arith()
    rep["BASE_NAMES"] = wrap(comp_names(BASE), 6)
    rep["BASE_NAMES_OFNAT"] = wrap(["pow_succ", "pow_zero"] + comp_names(BASE + ["ofNat"]), 6)
    rep["OFNAT"] = "\n".join(
        f"theorem ofNat_{f} (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Z11).{f} = "
        f"{'ofNat(n)' if i == 0 else 0} := rfl" for i, f in enumerate(F))
    rep["ZETA"] = lit(ZETA)
    rep["LAM"] = lit(LAM)
    rep["ZETA10"] = "-1 - ζ - " + " - ".join(f"ζ ^ {i}" for i in range(2, 10))
    rep["COMPONENTS"] = wrap_expr(
        "(x.a0 : Z11) + (x.a1 : Z11) * ζ + " +
        " + ".join(f"(x.a{i} : Z11) * ζ ^ {i}" for i in range(2, 10)), 6)
    rep["ZETA_POWERS"] = "\n".join(
        f"theorem ζ_pow_{k} : ζ ^ {k} = {lit(power(ZETA, k))} := by decide +kernel"
        for k in range(2, 10))
    rep["SIG"] = section_sig()
    rep["SIG_NAMES"] = wrap(comp_names(SIGS), 6)
    rep["TABLE"] = section_table()
    rep["TR_DEF"] = "10 * x.a0 - " + " - ".join(f"x.a{i}" for i in range(1, 10))
    rep["SUMSQ"] = " + ".join(f"x.a{i} ^ 2" for i in range(N))
    rep["SUM"] = " + ".join(f"x.a{i}" for i in range(N))
    rep["DIFFSQ"] = wrap_expr(" + ".join(f"(x.a{i} - x.a{j}) ^ 2"
                                         for i in range(N) for j in range(i + 1, N)), 6)
    rep["SQ_HINTS"] = ", ".join(f"sq_nonneg x.a{i}" for i in range(N))
    rep["TR_ZERO_CASES"] = "\n".join(
        f"  · exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith [{rep['SQ_HINTS']}] : "
        f"x.a{i} ^ 2 = 0)" for i in range(N))
    rep["TR_SUM"] = "x + " + " + ".join(f"{s} x" for s in SIGS)
    rep["ADJ"] = " * ".join(f"{s} x" for s in SIGS)
    rep["FIXED_HYPS"] = "\n".join(f"  have h{i} := congrArg Z11.a{i} h" for i in range(N))
    rep["FIXED_AT"] = " ".join(f"h{i}" for i in range(N))
    rep["SIG2_NAMES"] = ", ".join(f"sig2_a{i}" for i in range(N))
    rep["INTCAST_NAMES"] = ", ".join(f"intCast_a{i}" for i in range(N))
    rep["MUL_NAMES"] = ", ".join(f"mul_a{i}" for i in range(N))
    rep["OFNAT_NAMES"] = ", ".join(f"ofNat_a{i}" for i in range(N))
    rep["ADD_NAMES"] = ", ".join(f"add_a{i}" for i in range(N))
    rep["SUB_NAMES"] = ", ".join(f"sub_a{i}" for i in range(N))
    rep["NEG_NAMES"] = ", ".join(f"neg_a{i}" for i in range(N))
    rep["CONJ_NAMES"] = ", ".join(f"conj_a{i}" for i in range(N))
    rep["NM_SIG"] = section_nm_sig()
    rep["SQUARES_LIT"] = "⟨" + ", ".join(f"x.a{i} ^ 2" for i in range(N)) + "⟩"
    rep["CROSS"] = "⟨" + ",\n   ".join(wrap_expr(cross_comp(k), 3) for k in range(N)) + "⟩"
    rep["FROB_OBTAIN"] = "\n".join(
        f"  obtain ⟨t{i}, e{i}⟩ := exists_sq_eq x.a{i}" for i in range(N))
    rep["T_LIT"] = "⟨" + ", ".join(f"t{i}" for i in range(N)) + "⟩"
    rep["DVD_COMPS"] = " ∧ ".join(f"n ∣ x.a{i}" for i in range(N))
    rep["DVD_REFINE"] = "⟨" + ", ".join(f"⟨y.a{i}, by ring⟩" for i in range(N)) + "⟩"
    rep["DVD_RINTRO"] = "⟨" + ", ".join(f"⟨b{i}, e{i}⟩" for i in range(N)) + "⟩"
    rep["DVD_LIT"] = "⟨" + ", ".join(f"b{i}" for i in range(N)) + "⟩"
    rep["DVD_CASES"] = "\n".join(f"    · rw [e{i}]; ring" for i in range(N))
    rep["EV_MUL_C"] = " + ".join(f"x.a{i} * y.a{10 - i}" for i in range(1, 10))
    rep["LAM_QUOT"] = "⟨" + wrap(
        [" + ".join(f"x.a{i}" for i in range(j + 1)) + f" - {j + 1} * k" if j else "x.a0 - k"
         for j in range(N)], 6) + "⟩"
    rep["LAM10_UNIT"] = lit(LAM10_UNIT)
    rep["LAM10_INV"] = lit(LAM10_INV)
    C = AMGM_COEFFS
    rep["AMGM_Q"] = (
        f"{C['c3']} * (a ^ 3 + b ^ 3) + {C['c21']} * (a ^ 2 * b + a * b ^ 2) + "
        f"{C['c11']} * (a * b * (c + d + e)) +\n    {C['r3']} * (c ^ 3 + d ^ 3 + e ^ 3) + "
        f"{C['r21']} * (c ^ 2 * d + c ^ 2 * e + d ^ 2 * c + d ^ 2 * e + e ^ 2 * c + e ^ 2 * d) +\n"
        f"    {C['r111']} * (c * d * e)")
    v = ["a", "b", "c", "d", "e"]
    pairs = []
    for i, j in itertools.combinations(range(5), 2):
        rest = [v[k] for k in range(5) if k not in (i, j)]
        pairs.append((v[i], v[j], rest))
    rep["AMGM_REST"] = " +\n        ".join(
        f"({p} - {q}) ^ 2 * (amgmQ {p} {q} {' '.join(r)} + {' * '.join(r)})"
        for p, q, r in pairs[1:])
    out = template
    for k, val in rep.items():
        out = out.replace("@@" + k + "@@", val)
    assert "@@" not in out, out[out.index("@@"):][:60]
    return out


# ---------------------------------------------------------------------------------------------
# the output is cut into five files at these section headings, so that each can be checked alone

PARTS = [
    ("Basic", None,
     "Numbers with ten whole-number components",
     """The numbers `a₀ + a₁ζ + … + a₉ζ⁹` with `1 + ζ + … + ζ¹⁰ = 0` and whole `aᵢ`: ten integers and an
explicit product. The rules of arithmetic are proved component by component; nothing but whole
numbers is used. This file has the arithmetic and the special numbers `ζ` and `λ = 1 − ζ`."""),
    ("Conj", "/-! ### The conjugates",
     "The ten-component numbers: the conjugations `ζ ↦ ζ^k`",
     """The nine maps `σ_k : ζ ↦ ζ^k` (`k = 2, …, 10`), each a ring homomorphism given by an explicit
formula, and the table of their compositions."""),
    ("Norm", "/-! ### The trace and the trace form",
     "The ten-component numbers: trace form, norm, no zero divisors, units",
     """The trace form (a sum of squares of whole numbers), the norm (the product of the ten conjugates,
shown to be a whole number without writing a formula of degree 10), "the norm vanishes only at
zero" by halving, and from it: no zero divisors, and a number has an inverse exactly when its
norm is 1."""),
    ("Amgm", "/-! ### Norm against trace form",
     "The ten-component numbers: the norm is at most the fifth power of a tenth of the trace form",
     """The inequality that division with remainder rests on, `10⁵·Nm x ≤ (Tr x)⁵`, with its case of
equality. It is the inequality between the geometric and the arithmetic mean of five positive
numbers, carried out without real numbers."""),
    ("Lambda", "/-! ### The value at `ζ = 1`",
     "The ten-component numbers: the number `λ = 1 − ζ`",
     """`λ` divides a number exactly when 11 divides the sum of its components; `λ` is prime; and
`λ¹⁰` is 11 up to a unit."""),
]

IMPORTS = {
    "Basic": None,   # the template's own import lines
    "Conj": ["Fermat.Zeta11.Basic"],
    "Norm": ["Fermat.Zeta11.Conj"],
    "Amgm": ["Fermat.Zeta11.Norm"],
    "Lambda": ["Fermat.Zeta11.Amgm"],
}

GENERATED = ("GENERATED by `tools/gen_zeta11_basic.py` from `tools/gen_zeta11_basic.lean.in`; "
             "change those, not\nthis file.")


def split(text):
    """Cut the filled template at the section headings of PARTS."""
    cuts = []
    for name, marker, _, _ in PARTS[1:]:
        k = text.index("\n" + marker)
        cuts.append(k + 1)
    cuts.append(len(text))
    footer = "end Z11\n\nend Fermat.Zeta11\n"
    assert text.rstrip().endswith(footer.rstrip())
    out = {}
    start = 0
    for (name, marker, title, blurb), end in zip(PARTS, cuts):
        body = text[start:end]
        if name == "Basic":
            body = body.replace("HEADER_TODO", blurb)
            body = body.rstrip() + "\n\n" + footer
        else:
            head = "".join(f"import {m}\n" for m in IMPORTS[name])
            head += f"\n/-!\n# {title}\n\n{GENERATED}\n\n{blurb}\n-/\n\n"
            head += "set_option linter.unusedSimpArgs false\n\n"
            head += "namespace Fermat.Zeta11\n\nnamespace Z11\n\n"
            body = head + body.rstrip() + "\n"
            if name != "Lambda":
                body += "\n" + footer
        out[name] = body
        start = end
    return out


def main():
    self_test()
    if "--check" in sys.argv:
        print("formulas ok")
        return
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "gen_zeta11_basic.lean.in"), encoding="utf-8") as fh:
        template = fh.read()
    d = os.path.join(here, "..", "Fermat", "Zeta11")
    os.makedirs(d, exist_ok=True)
    for name, body in split(fill(template)).items():
        path = os.path.join(d, name + ".lean")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(body)
        print("wrote", os.path.normpath(path))


if __name__ == "__main__":
    main()
