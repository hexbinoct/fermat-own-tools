"""Write `Fermat/ThirtySeven/Eighteen/Principal.lean` from the file for 29.

    python3 tools/gen_eighteen_principal.py

`Fermat/TwentyNine/Fourteen/Principal.lean` is hand-written and is the model, as for
`tools/gen_fifteen_principal.py` (the file for 31), which this script follows: the parts that
are lists over the components are generated here, the rest is the model's text with the
numbers replaced. If the model changes, the line numbers used below (`sl(a, b)`) have to be
brought up to date; `python3 tools/gen_fifteen_principal.py --check` says whether they still
fit (the same line numbers are used there), and the landmarks checked in `sl` do too.

What is different at 37, and is written here and not taken from the model:

* the block from `tauSeq` to `phiHom` is not written: `Units.lean` of the same directory has
  it publicly, and is imported;
* the table reaches 412,059,375 and Hermite's bound is 389,112,747,916: `bound` comes after
  the table, and between the two there is the counting step of
  `Fermat/Lattice/Pigeonhole.lean` (the forty levels are recomputed here with
  `experiments/path_ab_count.py`).
"""
import math
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT + "/experiments")
from path_x_real import Real
from path_ab_count import levels as count_levels

src = open(ROOT + "/tools/gen_eleven_units.py").read()
i0 = src.index('NB = "\\x00"')
i1 = src.index('def wrap(')
i2 = src.index('\n\n\n', i1)
exec(src[i0:i2])

P = 37
R = Real(P)
N = R.n
E = R.EXP
I = range(N)
assert N == 18 and E == [1, 2, 4, 8, 16, 5, 10, 17, 3, 6, 12, 13, 11, 15, 7, 14, 9, 18]
MODEL = open(ROOT + "/Fermat/TwentyNine/Fourteen/Principal.lean").read().split("\n")
CHECK = open(ROOT + "/Fermat/ThirtySeven/Eighteen/PrimeCheck.lean").read()
COVER = open(ROOT + "/Fermat/ThirtySeven/Eighteen/PrimeCover.lean").read()
NUMW = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
        "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen", "seventeen", "eighteen"]
RN = f"R{N}"
bN = f"b{N}"
BN = f"B{N}"
TRI = N * (N - 1) // 2                 # 153

# ---------------------------------------------------------------- the numbers of the table
BOUND = 412059375                      # the reach of the table (tools/gen_eighteen_primes.py)
SQ = 20299                             # the primes up to SQ; (SQ + 1)^2 > BOUND
SMALLJ = 549
LOGB = 29                              # 2^LOGB > BOUND, and the coefficients are below 2^LOGB
NSPEC = 152
NPRIMES = "1,219,163"                  # computed with PARI/GP (forprime up to BOUND)
TOPJ = BOUND // P + 1
M1, M2 = 412059751, 412060343
assert (SQ + 1) ** 2 > BOUND and SQ ** 2 <= BOUND and 2 ** LOGB > BOUND > 2 ** (LOGB - 1)
assert f"theorem cover : Cover {SMALLJ} {TOPJ} :=" in COVER
assert f"def auxM1 : Nat := {M1}" in CHECK and f"def auxM2 : Nat := {M2}" in CHECK
assert f"theorem small_ok : ∀ j : Fin {SMALLJ}," in CHECK
assert f"  | [] => powsOK q {BOUND + 1}" in CHECK
assert f"(List.range {LOGB - 1}).all fun i =>" in CHECK
assert f"Nat.blt s {2 ** LOGB} &&" in CHECK and M1 < 2 ** LOGB and M2 < 2 ** LOGB
assert f"(fun d => Nat.ble d {SQ}) = true" in CHECK
assert f"(Nat.shiftRight (Nat.mul Z T) {40 * (N - 1)})" in CHECK
assert f"Nat.sub (Nat.add (Nat.mul {P} (sumSq Y)) {64 * N})" in CHECK
assert f"(Nat.blt (Nat.pow (traceOf Y) {N}) traceLim &&" in CHECK
assert f"def traceLim : Nat := {N ** N * (M1 * M2 - 2 ** LOGB) ** 2}\n" in CHECK
_i = CHECK.index("def specTab")
SPEC = [(int(a), int(b)) for a, b, _ in
        re.findall(r"\((\d+), (\d+), (\d+)\)", CHECK[_i:CHECK.index("]", _i)])]
assert len(SPEC) == NSPEC
assert sorted(set(b for _, b in SPEC)) == [2, 3, 6, 9, 18]
assert [a for a, b in SPEC if b > 3] == [2, 3, 7, 23]
assert sum(1 for _, b in SPEC if b == 3) == 14 and sum(1 for _, b in SPEC if b == 2) == 134
NTAB = len(re.findall(r"^import .*PrimeTab\d+$", COVER, re.M))
assert NTAB == 254
NBLOCKS = (SQ + 1 + 499) // 500
assert f"theorem spec_ok_{NBLOCKS - 1} : ∀ q : Fin {SQ + 1 - 500 * (NBLOCKS - 1)}," in CHECK
assert f"theorem spec_ok_{NBLOCKS} " not in CHECK

# ---------------------------------------------------------------- Hermite's bound
HERMITE = 389112747916
assert HERMITE ** 2 * N ** N * 3 ** TRI <= 4 ** TRI * P ** (N - 1)
assert (HERMITE + 1) ** 2 * N ** N * 3 ** TRI > 4 ** TRI * P ** (N - 1)

# ---------------------------------------------------------------- the levels of the count
# the parameters of `Fermat.Lattice.countLB`
CH, CV, CK, CW, Cw, CAMAX = 9, 5, 8, 181, 64, 27
assert N == 2 * CH and (2 * CV + 1) ** N < 2 ** Cw and 2 * N * CV < CW
_n, CUM = count_levels(P, 800)
CNT = dict(CUM)
LEVELS, L0 = [], BOUND + 1
while True:
    r = max(r for r, _ in CUM if (4 * r) ** N <= N ** N * (BOUND * L0) ** 2)
    LEVELS.append((r, CNT[r]))
    L0 = CNT[r]
    if L0 > HERMITE:
        break
assert len(LEVELS) == 40 and LEVELS[0] == (368, 469130823) and LEVELS[-1] == (785, 438095112881)
assert all(r < 800 for r, _ in LEVELS)


def count_lb(r):
    """`countLB 18 9 5 8 181 64 27 r` of `Fermat/Lattice/Pigeonhole.lean`, computed directly."""
    c = {(0, 0): 1}
    for _ in range(N):
        new = {}
        for (a, s), m in c.items():
            for v in range(-CV, CV + 1):
                if a + v * v <= CAMAX:
                    new[(a + v * v, s + v)] = new.get((a + v * v, s + v), 0) + m
        c = new
    tot = 0
    for (a, s), m in c.items():
        if -CH < s <= CH:
            tot += m * sum(1 for k in range(-CK, CK + 1)
                           if P * a - 2 * s * s + 2 * k * s + N * k * k <= r)
    return tot


# what the kernel will find: the lower bound is the exact count at every level
assert all(count_lb(r) == L for r, L in LEVELS)


def commas(n):
    return f"{n:,}"


def sl(a, b):
    return "\n".join(MODEL[a - 1:b])


# landmarks of the model (the slices below rely on its line numbers)
for _line, _text in ((128, "attribute [-instance]"), (235, "theorem B14f_comm"),
                     (302, "/-! ### (4)"), (355, "theorem means"), (361, "theorem bound"),
                     (372, "/-! ### (7a)"), (551, "/-! ### (7d)"), (605, "/-! ### (7e)"),
                     (955, "/-! ### (7f)"), (1116, "/-- The value of a ring homomorphism"),
                     (1252, "/-! #### The size of the norm"), (1321, "/-! ### (7g)"),
                     (1451, "/-- **For a prime `q ≢ ±1`"), (1537, "/-! ### (8)")):
    assert MODEL[_line - 1].startswith(_text), (_line, MODEL[_line - 1])

OLD = r"\b(13|14|15|23|24|25|27|28|29|133|520|896|3834|3835|14702908|14702909|16777216)\b"


def rep(s, pairs, old=OLD, keep=()):
    """Replace each pair; every pattern must occur, and afterwards no number of the model for
    29 may be left over (apart from the strings in `keep`)."""
    marks = []
    for k, (a, b) in enumerate(pairs):
        assert a in s, a
        mark = "\x01" + "".join(chr(97 + int(c)) for c in str(k)) + "\x02"
        s = s.replace(a, mark)
        marks.append((mark, b))
    t = s
    for x in keep:
        t = t.replace(x, "")
    assert not re.search(old, t), [l for l in t.split("\n") if re.search(old, l)]
    for mark, b in marks:
        s = s.replace(mark, b)
    return s


def names(s):
    """The replacements that are right everywhere: names of the ring, basis, form."""
    s = s.replace("R14", RN).replace("b14", bN).replace("B14", BN)
    s = s.replace("Fin 14", f"Fin {N}").replace("Fin 29", f"Fin {P}")
    s = s.replace("Fin.ofNat 29", f"Fin.ofNat {P}")
    s = s.replace("sh_fourteen", "sh_eighteen")
    s = s.replace("fourteen", "eighteen")
    return s


def wrapi(head, items, sep, tail, indent, width=100):
    """head + items joined by sep + tail, broken only between items."""
    lines, cur = [], head
    for k, it in enumerate(items):
        piece = it + (sep.rstrip() if k + 1 < len(items) else tail)
        if len(cur) + len(piece) > width:
            lines.append(cur.rstrip())
            cur = " " * indent
        cur += piece + (" " if k + 1 < len(items) else "")
    lines.append(cur.rstrip())
    return "\n".join(lines)


out = []
w = out.append
tup = lambda x: "⟨" + ", ".join(str(a) for a in x) + "⟩"
SUBS = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")

# ---------------------------------------------------------------- head of the body
w(rep(sl(128, 135), [("Fermat.TwentyNine.Fourteen", "Fermat.ThirtySeven.Eighteen")]))

# ---------------------------------------------------------------- (1), (2): lists
for i in I:
    w(f"theorem zsmul_x{i} (m : ℤ) (x : {RN}) : (m • x).x{i} = m * x.x{i} := by")
    w(f"  rw [zsmul_eq_mul, intCast_mul_x{i}]")
w("")
w(f"/-- The {NUMW[N]} components of a number, as a `ℤ`-linear bijection. -/")
w(f"def coordEquiv : {RN} ≃ₗ[ℤ] (Fin {N} → ℤ) where")
w(wrap("  toFun x := ![" + ", ".join(f"x.x{i}" for i in I) + "]", 4))
w(wrap("  invFun v := ⟨" + ", ".join(f"v {i}" for i in I) + "⟩", 4))
w("""  map_add' x y := by
    funext i
    fin_cases i <;> rfl
  map_smul' m x := by
    funext i
    fin_cases i""")
for i in I:
    w(f"    · exact zsmul_x{i} m x")
w(f"""  left_inv x := rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl

/-- The basis `e0, …, e{N - 1}` of the numbers over the whole numbers. -/
noncomputable def {bN} : Basis (Fin {N}) ℤ {RN} := Basis.ofEquivFun coordEquiv

/-- The {NUMW[N]} basis numbers, as a list. -/""")
w(wrap(f"def bvec : Fin {N} → {RN} := ![" + ", ".join(f"e{i}" for i in I) + "]", 2))
w(f"""
theorem {bN}_repr (x : {RN}) :
    ({bN}.repr x : Fin {N} → ℤ) =""")
w(wrapi("      ![", [f"x.x{i}" for i in I], ", ", "] := rfl", 8, 96))
w(f"""
theorem {bN}_apply (i : Fin {N}) : {bN} i = bvec i := by
  rw [{bN}, Basis.coe_ofEquivFun]
  fin_cases i <;> decide

instance : Module.Free ℤ {RN} := Module.Free.of_basis {bN}
instance : Module.Finite ℤ {RN} := Module.Finite.of_basis {bN}

/-! ### (2) The form -/

/-- The bilinear form of which `T` is the quadratic form, as a function. -/
def {BN}f (x y : {RN}) : ℤ :=""")
w(wrap(f"  {P} * (" + " + ".join(f"x.x{i} * y.x{i}" for i in I) + ") -", 4, "+"))
w(wrap("  2 * (" + " + ".join(f"x.x{i}" for i in I) + ") *", 4, "+"))
w(wrap("    (" + " + ".join(f"y.x{i}" for i in I) + ")", 6, "+"))
w(f"""
theorem {BN}f_add_left (x y z : {RN}) : {BN}f (x + y) z = {BN}f x z + {BN}f y z := by""")
w(wrap(f"  simp only [{BN}f, " + ", ".join(f"add_x{i}" for i in I) + "]", 4))
w(f"""  ring

theorem {BN}f_smul_left (m : ℤ) (x y : {RN}) : {BN}f (m • x) y = m • {BN}f x y := by""")
w(wrap(f"  simp only [{BN}f, " + ", ".join(f"zsmul_x{i}" for i in I) + ", smul_eq_mul]", 4))
w("  ring\n")

# ---------------------------------------------------------------- (2) end, (3)
w(rep(names(sl(235, 300)),
      [("27 on the diagonal", f"{P - 2} on the diagonal"),
       ("then 27 else -2", f"then {P - 2} else -2"),
       ("`(1, 29, …, 29)`", f"`(1, {P}, …, {P})`"),
       ("then 1 else 29)", f"then 1 else {P})"),
       ("29 ^ 13", f"{P} ^ {N - 1}")]))
w("")

# ---------------------------------------------------------------- (4)
w(rep(names(sl(302, 351)),
      [("m ^ 14", f"m ^ {N}"),
       ("  invFun x := sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh x))))))))))))",
        "  invFun x := " + "sh (" * (N - 2) + "sh x" + ")" * (N - 2)),
       ("detMul x ^ 14 = Nm x ^ 14", f"detMul x ^ {N} = Nm x ^ {N}")]))
w("")

# ---------------------------------------------------------------- (5)
w("/-! ### (5) The inequality of the means -/\n")
w(rep(names(sl(355, 359)),
      [(f"((14 : ℕ) : ℤ) ^ 14 ≤ {BN} x x ^ 14", f"(({N} : ℕ) : ℤ) ^ {N} ≤ {BN} x x ^ {N}")]))
w("")

# ---------------------------------------------------------------- (7a), (7b)
w(rep(names(sl(372, 512)), [("modulo 29", f"modulo {P}")]))
w("")

# ---------------------------------------------------------------- (7c)
w(f"""/-! ### (7c) The cofactors of `t_1 − t_c` in {P} -/

/-- The cofactors of `t_1 − t_c` in {P}, for `c ≠ ±1` (computed with the class `Real` of
`experiments/path_x_real.py`; `t_c = t_({P}−c)`). -/
def wt : Fin {P} → {RN} :=""")
items = []
for c in range(P):
    if c in (1, P - 1):
        items.append("0")
    else:
        d = R.sub(R.tk(1), R.tk(c))
        ok, q = R.divides(d, R.int(P))
        assert ok and R.mul(d, q) == R.int(P)
        items.append(tup(q))
text, cur = [], "  !["
for k, it in enumerate(items):
    piece = it + ("," if k + 1 < len(items) else "]")
    if len(cur) + len(piece) + 1 > 100:
        text.append(cur.rstrip())
        cur = "    "
    cur += piece + " "
text.append(cur.rstrip())
w("\n".join(text))
w(f"""
/-- **For `c ≠ ±1` modulo {P} the number `t_1 − t_c` divides {P}.** -/
theorem tk_sub_mul_wt : ∀ c : Fin {P}, c ≠ 1 → c ≠ {P - 1} → (tk 1 - tk c) * wt c = {P} := by
  decide +kernel
""")

# ---------------------------------------------------------------- (7d)
s = names(sl(551, 603))
a = "\n".join(["  rcases hP.mem_or_mem h with h | h"] * 13)
assert a in s
s = s.replace(a, "\n".join(["  rcases hP.mem_or_mem h with h | h"] * (N - 1)))
w(rep(s, []))
w("")

# ---------------------------------------------------------------- (7e)
w(f"""/-! ### (7e) Homomorphisms to a commutative ring

The homomorphisms to a commutative ring `A` that send `t₁` to `r` are those of `Units.lean`:
the sequence `tauSeq r` (`τ_0 = 2`, `τ_1 = r`, `τ_(k+1) = r·τ_k − τ_(k−1)`), the map `phi`
(`t_k ↦ τ_k`) and, if `τ_{N + 1} = τ_{N}` and `1 + τ_1 + … + τ_{N} = 0`, the ring homomorphism `phiHom r`.
(In the files for 29 and 31 this file declares them. For 37 the file of the units needs them
as well and declares them publicly, so they are taken from there.) -/
""")

# ---------------------------------------------------------------- (7f) the middle digit
C0, C1, C5 = LOGB, LOGB + 1, LOGB + 5   # the coefficients are below 2^C0
w(rep(names(sl(955, 1071)), [
    # rval_le, dot_le, mid_aux, mid_eq: the coefficients are below 2^29 now
    ("(∀ a ∈ as, a < 2 ^ 24) →\n    2 ^ 40 * rval as ≤ 2 ^ 25 * (2 ^ 40) ^ as.length",
     f"(∀ a ∈ as, a < 2 ^ {C0}) →\n    2 ^ 40 * rval as ≤ 2 ^ {C1} * (2 ^ 40) ^ as.length"),
    ("have ha : a < 2 ^ 24 :=", f"have ha : a < 2 ^ {C0} :="),
    ("a * (2 ^ 40) ^ as.length ≤ 2 ^ 24 * (2 ^ 40) ^ as.length",
     f"a * (2 ^ 40) ^ as.length ≤ 2 ^ {C0} * (2 ^ 40) ^ as.length"),
    ("(∀ y ∈ ys, y ≤ 15) → (∀ a ∈ as, a < 2 ^ 24) →\n    dot ys as ≤ 15 * 2 ^ 24 * as.length",
     f"(∀ y ∈ ys, y ≤ 15) → (∀ a ∈ as, a < 2 ^ {C0}) →\n"
     f"    dot ys as ≤ 15 * 2 ^ {C0} * as.length"),
    ("have h1 : y * a ≤ 15 * 2 ^ 24 :=", f"have h1 : y * a ≤ 15 * 2 ^ {C0} :="),
    ("`y_i` at most 15 and the `a_i` below `2^24`)",
     f"`y_i` at most 15 and the `a_i` below `2^{C0}`)"),
    ("    (∀ a ∈ as, a < 2 ^ 24) → ∃ L H : ℕ,", f"    (∀ a ∈ as, a < 2 ^ {C0}) → ∃ L H : ℕ,"),
    ("      L ≤ 2 ^ 29 * as.length * (2 ^ 40) ^ as.length",
     f"      L ≤ 2 ^ {C5} * as.length * (2 ^ 40) ^ as.length"),
    ("2 ^ 40 * y * (2 ^ 40 * rval as) ≤ 2 ^ 40 * 15 * (2 ^ 25 * (2 ^ 40) ^ as.length)",
     f"2 ^ 40 * y * (2 ^ 40 * rval as) ≤ 2 ^ 40 * 15 * (2 ^ {C1} * (2 ^ 40) ^ as.length)"),
    ("""      have e1 : 2 ^ 40 * 15 * (2 ^ 25 * (2 ^ 40) ^ as.length) +
          2 ^ 40 * (2 ^ 29 * as.length * (2 ^ 40) ^ as.length) =
          (15 * 2 ^ 25 + 2 ^ 29 * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring
      have e2 : 2 ^ 29 * (as.length + 1) * ((2 ^ 40) ^ as.length * 2 ^ 40) =
          (2 ^ 29 + 2 ^ 29 * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring""",
     f"""      have e1 : 2 ^ 40 * 15 * (2 ^ {C1} * (2 ^ 40) ^ as.length) +
          2 ^ 40 * (2 ^ {C5} * as.length * (2 ^ 40) ^ as.length) =
          (15 * 2 ^ {C1} + 2 ^ {C5} * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring
      have e2 : 2 ^ {C5} * (as.length + 1) * ((2 ^ 40) ^ as.length * 2 ^ 40) =
          (2 ^ {C5} + 2 ^ {C5} * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring"""),
    ("""/-- **The middle digit.** For eighteen digits `y_i ≤ 15` and eighteen coefficients `a_i < 2^24`,
the digit number 13, to the base `2^40`, of the product of `Σ y_i·2^(40i)` and
`Σ a_i·2^(40(13−i))` is `Σ y_i·a_i`. -/
theorem mid_eq (ys as : List ℕ) (hl : ys.length = 14) (hl' : as.length = 14)
    (hy : ∀ y ∈ ys, y ≤ 15) (ha : ∀ a ∈ as, a < 2 ^ 24) :""",
     f"""/-- **The middle digit.** For eighteen digits `y_i ≤ 15` and eighteen coefficients
`a_i < 2^{C0}`, the digit number {N - 1}, to the base `2^40`, of the product of `Σ y_i·2^(40i)` and
`Σ a_i·2^(40({N - 1}−i))` is `Σ y_i·a_i`. -/
theorem mid_eq (ys as : List ℕ) (hl : ys.length = {N}) (hl' : as.length = {N})
    (hy : ∀ y ∈ ys, y ≤ 15) (ha : ∀ a ∈ as, a < 2 ^ {C0}) :"""),
    ("have hL' : L < (2 ^ 40) ^ 15 :=", f"have hL' : L < (2 ^ 40) ^ {N + 1} :="),
    ("have e0 : (2 : ℕ) ^ 520 = (2 ^ 40) ^ 13 :=",
     f"have e0 : (2 : ℕ) ^ {40 * (N - 1)} = (2 ^ 40) ^ {N - 1} :="),
    ("""  have e1 : zval ys * rval as / (2 ^ 40) ^ 13 =
      (2 ^ 40) ^ 2 * (zval ys * rval as) / ((2 ^ 40) ^ 2 * (2 ^ 40) ^ 13) :=""",
     f"""  have e1 : zval ys * rval as / (2 ^ 40) ^ {N - 1} =
      (2 ^ 40) ^ 2 * (zval ys * rval as) / ((2 ^ 40) ^ 2 * (2 ^ 40) ^ {N - 1}) :="""),
    ("have e2 : zval ys * rval as / 2 ^ 520 =",
     f"have e2 : zval ys * rval as / 2 ^ {40 * (N - 1)} ="),
    ("""      show L + (2 ^ 40) ^ (14 + 1) * dot ys as + (2 ^ 40) ^ (14 + 2) * H =
        L + (2 ^ 40) ^ 15 * (dot ys as + 2 ^ 40 * H) by ring,""",
     f"""      show L + (2 ^ 40) ^ ({N} + 1) * dot ys as + (2 ^ 40) ^ ({N} + 2) * H =
        L + (2 ^ 40) ^ {N + 1} * (dot ys as + 2 ^ 40 * H) by ring,"""),
], keep=("≤ 15", "at most 15", "40 * 15 *")))
w("")

# ---------------------------------------------------------------- the stored number
w(f"""/-! #### The stored number and its digits -/

/-- The {NUMW[N]} hexadecimal digits of `Y`. -/
def digs (Y : ℕ) : List ℕ :=""")
w(wrapi("  [", [f"dig{i} Y" for i in I], ", ", "]", 4, 96))
w("""
theorem digs_le (Y : ℕ) : ∀ y ∈ digs Y, y ≤ 15 := by
  intro y hy
  simp only [digs, List.mem_cons, List.not_mem_nil, or_false] at hy""")
w(f"  rcases hy with {' | '.join(['h'] * N)} <;>")
w(f"""    rw [h] <;> exact Nat.and_le_right

theorem spread_eq (Y : ℕ) : spread Y = zval (digs Y) := by
  -- `unfold`, not `rw`: `rw [spread]` goes on to try `rfl`, which unfolds the shift by {40 * (N - 1)}
  unfold spread
  simp only [digs, zval, nat_add, nat_shl]""")
w("  rw [" + ",\n    ".join(f"show (2 : ℕ) ^ {40 * k} = (2 ^ 40) ^ {k} by rw [← pow_mul]"
                            for k in range(2, N)) + "]")
tn = [f"t{str(E[i]).translate(SUBS)}" for i in I]
w("""  generalize (2 : ℕ) ^ 40 = B
  ring
""")
w("""/-- **The number stored in `Y`**: the coefficient of `t_k` is the hexadecimal digit number""")
w(wrapi("`k − 1` of `Y`, minus 8. (The components are in the order of the basis: `", tn, ", ",
        "`.) -/", 0, 96))
w(f"def numOf (Y : ℕ) : {RN} :=")
w(wrapi("  ⟨", [f"(dig{E[i] - 1} Y : ℤ) - 8" for i in I], ", ", "⟩", 4))
w(f"""
/-- `t₁, …, t{str(N).translate(SUBS)}` in the order of their indices. -/""")
w(wrap(f"def tlist : List {RN} := [" + ", ".join(f"t{k}" for k in range(1, N + 1)) + "]", 2))
w("")

# ---------------------------------------------------------------- map_numOf … cast_modmul
w(rep(names(sl(1116, 1164)),
      [("`t₁ + … + t₁₄ = −1`", f"`t₁ + … + t{str(N).translate(SUBS)} = −1`"),
       ("  (List.range 14).map fun i => R / (2 ^ 40) ^ (13 - i) % 2 ^ 40",
        f"  (List.range {N}).map fun i => R / (2 ^ 40) ^ ({N - 1} - i) % 2 ^ 40"),
       ("they are below `2^24`", f"they are below `2^{C0}`"),
       ("`t₁, …, t₁₄`. For", f"`t₁, …, t{str(N).translate(SUBS)}`. For"),
       ("(∀ a ∈ unpack R, a < 2 ^ 24) ∧", f"(∀ a ∈ unpack R, a < 2 ^ {C0}) ∧")]))
w("")

# ---------------------------------------------------------------- map_prodConj … aux
cz = ", ".join(f"conjs_{NUMW[j]}" for j in I)
w(f"""/-- The product of the values of a homomorphism at the {NUMW[N]} conjugates is its value at the
norm. -/
theorem map_prodConj {{A : Type*}} [CommRing A] (φ : {RN} →+* A) (x : {RN}) :""")
w(wrapi("    ", [f"(φ.comp (conjs {j})) x" for j in I], " * ", " =", 6, 98))
w("""      ((Nm x : ℤ) : A) := by
  have h := congrArg φ (prodConj_eq_Nm x)
  rw [map_intCast, prodConj] at h
  simp only [map_mul] at h""")
w(wrap(f"  simpa only [RingHom.comp_apply, {cz}] using h", 4))
w(f"""
/-- **The norm of the stored number modulo `m`**, as the table computes it: the product of the
{NUMW[N]} values. -/
theorem cast_prod {{m : ℕ}} (φ : {RN} →+* ZMod m) (rows : Fin {N} → ℕ)
    (h : ∀ j, RowOK (φ.comp (conjs j)) (rows j)) (Y : ℕ) :""")
w(wrap("    ((val m (spread Y) (rows 0) : ℕ) : ZMod m) * " +
       " * ".join(f"(val m (spread Y) (rows {j}) : ℕ)" for j in range(1, N)) + " =", 6, "*"))
w("      ((Nm (numOf Y) : ℤ) : ZMod m) := by")
w(wrap("  rw [" + ", ".join(f"cast_val _ (h {j})" for j in I) + ", map_prodConj]", 4))
w("""
/-! #### The two auxiliary primes -/
""")
for a, sub in ((1, "₁"), (2, "₂")):
    ts = lambda k: f"tauSeq (auxR{a} : ZMod auxM{a}) {k}"
    w(wrap(f"theorem aux{a}_fold : {ts(N + 1)} = {ts(N)} := by", 2))
    w("  decide +kernel\n")
    w(wrap(f"theorem aux{a}_sum : 1 + " + " + ".join(ts(k) for k in range(1, N + 1)) + " = 0 := by",
           4, "+"))
    w(f"""  decide +kernel

/-- The homomorphism to the whole numbers modulo `auxM{a}` that sends `t₁` to `auxR{a}`. -/
def φ{sub} : {RN} →+* ZMod auxM{a} := phiHom (auxR{a} : ZMod auxM{a}) aux{a}_fold aux{a}_sum

/-- The {NUMW[N]} packed rows modulo `auxM{a}`. -/
def rows{a} : Fin {N} → ℕ :=""")
    w(wrap("  ![" + ", ".join(f"row{a}_{j}" for j in I) + "]", 4))
    w("")
    if a == 1:
        w("/-- The row number `j` holds the values of the homomorphism `φ₁` after `j` "
          "conjugations. -/")
    w(f"""theorem rows{a}_ok : ∀ j, RowOK (φ{sub}.comp (conjs j)) (rows{a} j) := by decide +kernel

theorem cast_prod{a} (Y : ℕ) :
    ((prod{a} (spread Y) : ℕ) : ZMod auxM{a}) = ((Nm (numOf Y) : ℤ) : ZMod auxM{a}) := by
  simp only [prod{a}, cast_modmul]
  exact cast_prod φ{sub} rows{a} rows{a}_ok Y
""")

# ---------------------------------------------------------------- the size
w(rep(names(sl(1252, 1319)),
      [("((Nat.mul 29 (sumSq Y) + 896 : ℕ) : ℤ)", f"((Nat.mul {P} (sumSq Y) + {64 * N} : ℕ) : ℤ)"),
       ("14 ^ 14", f"{N} ^ {N}"), ("(14 : ℤ) ^ 14", f"({N} : ℤ) ^ {N}"),
       ("16777216", str(2 ** LOGB)),
       ("(h : traceOf Y ^ 14 < traceLim)", f"(h : traceOf Y ^ {N} < traceLim)"),
       ("have h2 : T (numOf Y) ^ 14 ≤ (traceOf Y : ℤ) ^ 14 :=",
        f"have h2 : T (numOf Y) ^ {N} ≤ (traceOf Y : ℤ) ^ {N} :="),
       ("pow_le_pow_left₀ (T_nonneg _) (T_numOf_le Y) 14",
        f"pow_le_pow_left₀ (T_nonneg _) (T_numOf_le Y) {N}"),
       ("have h3 : (traceOf Y : ℤ) ^ 14 <", f"have h3 : (traceOf Y : ℤ) ^ {N} <"),
       ("minus `2^24`", f"minus `2^{LOGB}`"), ("`s < 2^24`", f"`s < 2^{LOGB}`")]))
w("")

# ---------------------------------------------------------------- (7g)
w(rep(names(sl(1321, 1426)),
      [("`PrimeTab01.lean`", "`PrimeTab001.lean`"),
       # 152 entries: `decide` without the kernel runs into the limit of recursion
       ("theorem specTab_pos : ∀ e ∈ specTab, 0 < e.2.1 := by decide",
        "theorem specTab_pos : ∀ e ∈ specTab, 0 < e.2.1 := by decide +kernel"),
       ("3834", str(SQ)), ("14,702,908", commas(BOUND)), ("14702908", str(BOUND)),
       ("14702909", str(BOUND + 1)),
       ("modulo 29", f"modulo {P}"), ("68,077 entries", f"{NPRIMES} entries"),
       ("Below `29·133`", f"Below `{P}·{SMALLJ}`"),
       ("(hmod : q % 29 = 1 ∨ q % 29 = 28)", f"(hmod : q % {P} = 1 ∨ q % {P} = {P - 1})"),
       ("q / 29 < 133", f"q / {P} < {SMALLJ}"),
       ("small_ok ⟨q / 29, hj⟩", f"small_ok ⟨q / {P}, hj⟩"),
       ("have e : 29 * (q / 29) + 1 = q", f"have e : {P} * (q / {P}) + 1 = q"),
       ("have e : 29 * (q / 29) + 28 = q", f"have e : {P} * (q / {P}) + {P - 1} = q"),
       ("cover (q / 29)", f"cover (q / {P})"),
       ("(hf' : f ≤ 23)", f"(hf' : f ≤ {LOGB - 1})"),
       ("(hmod : q ^ f % 29 = 1 ∨ q ^ f % 29 = 28)",
        f"(hmod : q ^ f % {P} = 1 ∨ q ^ f % {P} = {P - 1})"),
       ("(Nat.beq (q ^ f % 29) 1 || Nat.beq (q ^ f % 29) 28)",
        f"(Nat.beq (q ^ f % {P}) 1 || Nat.beq (q ^ f % {P}) {P - 1})")]))
w("")

# ---------------------------------------------------------------- specOK_of_lt
w(f"""/-- The {NBLOCKS} checks `spec_ok_0`, …, `spec_ok_{NBLOCKS - 1}` together. -/
theorem specOK_of_lt {{q : ℕ}} (h : q < {SQ + 1}) : specOK q = true := by
  have key : ∀ b n : ℕ, (∀ i : Fin n, specOK (i.val + b) = true) → b ≤ q → q < b + n →
      specOK q = true := by
    intro b n hb h1 h2
    have h3 := hb ⟨q - b, by omega⟩
    rwa [show q - b + b = q by omega] at h3
  rcases lt_or_ge q 500 with h0 | h0
  · exact key 0 500 spec_ok_0 (by omega) (by omega)""")
for k in range(1, NBLOCKS - 1):
    w(f"  rcases lt_or_ge q {500 * (k + 1)} with h{k} | h{k}")
    w(f"  · exact key {500 * k} 500 spec_ok_{k} h{k - 1} (by omega)")
w(f"  · exact key {500 * (NBLOCKS - 1)} {SQ + 1 - 500 * (NBLOCKS - 1)} spec_ok_{NBLOCKS - 1} "
  f"h{NBLOCKS - 2} (by omega)")
w("")

# ---------------------------------------------------------------- exists_natAbs_Nm_eq_pow, (7h)
w(rep(names(sl(1451, 1535)),
      [("14,702,908", commas(BOUND)), ("14702908", str(BOUND)),
       ("modulo 29", f"modulo {P}"), ("the 42 entries", f"the {NSPEC} entries"),
       ("`q ≤ 3834`", f"`q ≤ {SQ}`"), ("3835", str(SQ + 1)),
       ("(hmod : q ^ f % 29 = 1 ∨ q ^ f % 29 = 28)",
        f"(hmod : q ^ f % {P} = 1 ∨ q ^ f % {P} = {P - 1})"),
       ("(hq1 : ¬(q % 29 = 1 ∨ q % 29 = 28))", f"(hq1 : ¬(q % {P} = 1 ∨ q % {P} = {P - 1}))"),
       ("hf23", f"hf{LOGB - 1}"), ("f ≤ 23", f"f ≤ {LOGB - 1}"),
       ("have h1 : 2 ^ 24 ≤ 2 ^ f", f"have h1 : 2 ^ {LOGB} ≤ 2 ^ f"),
       (f"Fin.ofNat {P} P.cardQuot = 28", f"Fin.ofNat {P} P.cardQuot = {P - 1}"),
       ("P.cardQuot % 29 = 1 ∨ P.cardQuot % 29 = 28",
        f"P.cardQuot % {P} = 1 ∨ P.cardQuot % {P} = {P - 1}"),
       ("by_cases hq1 : q % 29 = 1 ∨ q % 29 = 28",
        f"by_cases hq1 : q % {P} = 1 ∨ q % {P} = {P - 1}"),
       ("`t_1 − t_k` divides 29, so 29 is in the ideal, and so is a number of norm 29",
        f"`t_1 − t_k` divides {P}, so {P} is in the ideal, and so is a number of norm {P}"),
       ("h29'", f"h{P}'"), ("h29", f"h{P}"), ("P.cardQuot = 29", f"P.cardQuot = {P}"),
       ("Nat.Prime 29", f"Nat.Prime {P}")]))
w("")

# ---------------------------------------------------------------- (8) Hermite's bound
w(f"""/-! ### (8) Hermite's bound

The general theorem (`Fermat.Lattice.isPrincipalIdealRing_of_short'`) asks for the maximal
ideals with at most `k` residues to be principal for every `k` with
`k²·{N}^{N}·3^{TRI} ≤ 4^{TRI}·{P}^{N - 1}`. For 29 and 31 the table reaches the largest such `k`. Here it is
{commas(HERMITE)}, about 944 times the reach of the table. -/
""")
w(rep(names(sl(361, 370)),
      [("((14 : ℕ) : ℤ) ^ 14 * 3 ^ (14 * (14 - 1) / 2)",
        f"(({N} : ℕ) : ℤ) ^ {N} * 3 ^ ({N} * ({N} - 1) / 2)"),
       ("4 ^ (14 * (14 - 1) / 2)", f"4 ^ ({N} * ({N} - 1) / 2)"),
       ("14702908", str(HERMITE)), ("14702909", str(HERMITE + 1))]))
assert BOUND * 944 < HERMITE < BOUND * 945

# ---------------------------------------------------------------- (9) the count
lv = ", ".join(f"({r}, {L})" for r, L in LEVELS)
w(f"""
/-! ### (9) Between the table and Hermite's bound: counting short numbers

`Fermat/Lattice/Pigeonhole.lean`: if more than `N` numbers have `T ≤ r`, two of them are
congruent modulo an ideal with `N` residues, and their difference `d ≠ 0` is in the ideal and
has `T d ≤ 4r`, so `|Nm d| ≤ (4r/{N})^{N // 2}` by the inequality of the means. If that is at most
`{BOUND}·N`, the ideal is principal: it contains `d`, the multiples of `d` have at most
{BOUND} times as many residues as the ideal, and the maximal ideals with at most {BOUND}
residues are principal (the table; `Fermat.Lattice.isPrincipal_of_small`).

What this file supplies: the inequality `T (x − y) ≤ 2·T x + 2·T y`; the list `levels` of
forty pairs `(r, L)`, with two checks by the kernel: `(4r)^{N} ≤ {N}^{N}·({BOUND}·L')²` for the `L'`
of the pair before (`levels_chain`; for the first pair `L' = {BOUND + 1}`), and at least `L`
numbers have `T ≤ r` (`levels_count`, `levels_short`). The number `N` of residues of an ideal
with `{BOUND} < N ≤ {HERMITE}` is below the first `L` or between two consecutive ones,
and the last `L` is above {HERMITE}.

The count is `Fermat.Lattice.countLB`: it reads the number of vectors `y` with entries between
−{CV} and {CV}, with a given sum of squares up to {CAMAX} and a given sum between −{CH - 1} and {CH}, off the
digits of one power of a natural number, and counts the `x = y + k·(1, …, 1)` with `|k| ≤ {CK}`
and `{P}·Σxᵢ² − 2·(Σxᵢ)² ≤ r`. (The pairs were computed with `experiments/path_ab_count.py`: `L` is
the exact number of `x` with `T x ≤ r`, and each `r` is the largest that the chain allows. The
kernel only checks that the count reaches `L`.) -/

/-- **The parallelogram rule for the trace form.** -/
theorem T_add_add_T_sub (x y : {RN}) : T (x + y) + T (x - y) = 2 * T x + 2 * T y := by
  rw [← {BN}_self, ← {BN}_self, ← {BN}_self, ← {BN}_self]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

theorem T_sub_le (x y : {RN}) : T (x - y) ≤ 2 * T x + 2 * T y := by
  have h1 := T_add_add_T_sub x y
  have h2 := T_nonneg (x + y)
  omega

/-- The inequality of the means, with the trace form `T`. -/
theorem means_T (x : {RN}) : Nm x ^ 2 * (({N} : ℕ) : ℤ) ^ {N} ≤ T x ^ {N} := by
  have h := means x
  rwa [{BN}_self] at h

/-- The trace form of the number with the components `y` is the form of `Pigeonhole.lean`. -/
theorem T_coordEquiv_symm (y : Fin {N} → ℤ) : T (coordEquiv.symm y) = Fermat.Lattice.Tf {N} y := by
  rw [T_eq, Fermat.Lattice.Tf, Fermat.Lattice.sq_cast, Fermat.Lattice.sm, sum_univ_eighteen,
    sum_univ_eighteen]""")
sqs = [f"y {i} ^ 2" for i in I]
sms = [f"y {i}" for i in I]
w(wrapi(f"  change {P} * (", sqs, " + ", ") -", 6))
w(wrapi("      2 * (", sms, " + ", ") ^ 2 =", 8))
w(wrapi(f"    (2 * (({N} : ℕ) : ℤ) + 1) * (", sqs, " + ", ") -", 6))
w(wrapi("      2 * (", sms, " + ", ") ^ 2", 8))
w(f"""  norm_num

/-- The levels `(r, L)`: at least `L` numbers have `T ≤ r`. -/
def levels : List (ℕ × ℕ) :=""")
w(wrapi("  [", [f"({r}, {L})" for r, L in LEVELS], ", ", "]", 4))
w(f"""
/-- The radius of each level is small enough for the ideals with at least as many residues as
the level before counts, and the first for those with more than {commas(BOUND)} residues. -/
theorem levels_chain : Fermat.Lattice.Chain {N} {BOUND} {BOUND + 1} levels := by
  decide +kernel

/-- The count of `Pigeonhole.lean` reaches the number `L` of each level. -/
theorem levels_count :
    ∀ e ∈ levels, e.2 ≤ Fermat.Lattice.countLB {N} {CH} {CV} {CK} {CW} {Cw} {CAMAX} e.1 := by
  decide +kernel

/-- For each level `(r, L)` there are at least `L` numbers with `T ≤ r`. -/
theorem levels_short : ∀ e ∈ levels, ∃ X : Finset {RN}, e.2 ≤ X.card ∧ ∀ x ∈ X, T x ≤ e.1 := by
  intro e he
  obtain ⟨X, hc, hT⟩ := Fermat.Lattice.exists_short_finset_of_levels {N} {CH} {CV} {CK} {CW} {Cw} {CAMAX} rfl
    (by decide) (by decide) levels levels_count e he
  refine ⟨X.map coordEquiv.symm.toEquiv.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map]
    exact hc
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    change T (coordEquiv.symm y) ≤ e.1
    rw [T_coordEquiv_symm]
    exact hT y hy

/-- **Every maximal ideal with at most {commas(HERMITE)} residues is principal**: up to
{commas(BOUND)} residues by the table, from there on by the count. -/
theorem isPrincipal_of_cardQuot_le_hermite (P : Ideal {RN}) (hP : P.IsMaximal)
    (hk : P.cardQuot ≤ {HERMITE}) : P.IsPrincipal :=
  Fermat.Lattice.isPrincipal_maximal_of_levels (n := {N}) (by norm_num) T Nm T_nonneg T_sub_le
    cardQuot_span_singleton means_T {BOUND} isPrincipal_of_cardQuot_le {BOUND + 1} levels
    levels_chain levels_short (le_refl _) {HERMITE}
    ⟨({LEVELS[-1][0]}, {LEVELS[-1][1]}), by decide, by decide⟩ P hP hk

/-! ### (10) Every ideal is principal -/

/-- **Every ideal of the numbers with {NUMW[N]} components is principal.** -/
instance : IsPrincipalIdealRing {RN} :=
  Fermat.Lattice.isPrincipalIdealRing_of_short' (by norm_num) {bN} {BN} {BN}_symm {BN}_pos Nm
    natAbs_det_leftMulMatrix means {HERMITE} bound isPrincipal_of_cardQuot_le_hermite

end Fermat.ThirtySeven.Eighteen

#print axioms Fermat.ThirtySeven.Eighteen.instIsPrincipalIdealRing{RN}
#print axioms Fermat.ThirtySeven.Eighteen.normIs_sound
#print axioms Fermat.ThirtySeven.Eighteen.isPrincipal_of_cardQuot_le_hermite""")

HEAD = open(os.path.join(ROOT, "tools", "gen_eighteen_principal_head.txt")).read()
for a, b in (("@BOUND@", commas(BOUND)), ("@HERMITE@", commas(HERMITE)), ("@NPRIMES@", NPRIMES),
             ("@NSPEC@", str(NSPEC)), ("@NTAB@", str(NTAB)), ("@M1@", str(M1)), ("@M2@", str(M2)),
             ("@SQ@", str(SQ)), ("@SMALLJ@", str(SMALLJ)), ("@TOPJ@", str(TOPJ)),
             ("@NBLOCKS1@", str(NBLOCKS - 1)), ("@NALL@", commas(1219163 + NSPEC)),
             ("@LASTR@", str(LEVELS[-1][0])), ("@LASTL@", commas(LEVELS[-1][1])),
             ("@FIRSTR@", str(LEVELS[0][0])), ("@FIRSTL@", commas(LEVELS[0][1]))):
    assert a in HEAD, a
    HEAD = HEAD.replace(a, b)
assert "@" not in HEAD and str(HERMITE) in HEAD and str(BOUND) in HEAD
# Minkowski's bound, quoted in the head: 18!/18^18·√(37^17), about 3476566.8
_mk = math.factorial(N) ** 2 * P ** (N - 1)
assert (34765668 * N ** N) ** 2 < 100 * _mk < (34765669 * N ** N) ** 2
assert "3476566.8" in HEAD

body = "\n".join(out) + "\n"
text = HEAD + body
long = [(k + 1, len(l)) for k, l in enumerate(text.split("\n")) if len(l) > 100]
assert not long, long
dest = os.path.join(ROOT, "Fermat", "ThirtySeven", "Eighteen", "Principal.lean")
with open(dest, "w") as fh:
    fh.write(text)
print(f"wrote {dest}: {len(text.splitlines())} lines")
