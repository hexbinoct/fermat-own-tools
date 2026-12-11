"""Write `Fermat/ThirtyOne/Fifteen/Principal.lean` from the file for 29.

    python3 tools/gen_fifteen_principal.py            writes the file for 31
    python3 tools/gen_fifteen_principal.py --check    checks that, run with 29, the script
                                                      reproduces the model from its line 128 on

`Fermat/TwentyNine/Fourteen/Principal.lean` is hand-written and is the model: the parts that
are lists over the components are generated here, the rest is the model's text with the
numbers replaced (reviewed by diff when it was made, journal entry 44). The module docstring
and the imports of the file for 31 are in `tools/gen_fifteen_principal_head.txt`. If the
model changes, the line numbers used below (`sl(a, b)`) have to be brought up to date; the
check says whether they still fit.
"""
import re
import sys

import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHECK = "--check" in sys.argv
sys.path.insert(0, ROOT + "/experiments")
from path_x_real import Real

src = open(ROOT + "/tools/gen_eleven_units.py").read()
i0 = src.index('NB = "\\x00"')
i1 = src.index('def wrap(')
i2 = src.index('\n\n\n', i1)
exec(src[i0:i2])

P = 29 if CHECK else 31
R = Real(P)
N = R.n
E = R.EXP
I = range(N)
IDX = {k: i for i, k in enumerate(E)}
MODEL = open(ROOT + "/Fermat/TwentyNine/Fourteen/Principal.lean").read().split("\n")
WORD = {14: "fourteen", 15: "fifteen", 13: "thirteen"}
NUMW = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
        "eleven", "twelve", "thirteen", "fourteen", "fifteen"]
ORD = {14: "fourteenth", 15: "fifteenth", 16: "sixteenth"}
RN = f"R{N}"
bN = f"b{N}"
BN = f"B{N}"
BOUND = {29: 14702908, 31: 150706188}[P]
SQ = {29: 3834, 31: 12276}[P]          # the primes up to SQ; (SQ + 1)^2 > BOUND
SMALLJ = {29: 133, 31: 397}[P]
LOGB = {29: 24, 31: 28}[P]             # 2^LOGB > BOUND
NSPEC = {29: 42, 31: 19}[P]
NPRIMES = {29: "68,077", 31: "565,639"}[P]
TOPJ = BOUND // P + 1
assert (SQ + 1) ** 2 > BOUND and 2 ** LOGB > BOUND
assert BOUND ** 2 * N ** N * 3 ** (N * (N - 1) // 2) <= 4 ** (N * (N - 1) // 2) * P ** (N - 1)
assert (BOUND + 1) ** 2 * N ** N * 3 ** (N * (N - 1) // 2) > 4 ** (N * (N - 1) // 2) * P ** (N - 1)
SUBS = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")


def commas(n):
    return f"{n:,}"


def sl(a, b):
    return "\n".join(MODEL[a - 1:b])


def rep(s, pairs, count=None):
    """Replace each pair; every pattern must occur (so that nothing is silently missed)."""
    for a, b in pairs:
        assert a in s, a
        s = s.replace(a, b)
    return s


def names(s):
    """The replacements that are right everywhere: names of the ring, basis, form."""
    if P == 29:
        return s
    s = s.replace("R14", RN).replace("b14", bN).replace("B14", BN)
    s = s.replace("Fin 14", f"Fin {N}").replace("Fin 29", f"Fin {P}")
    s = s.replace("Fin.ofNat 29", f"Fin.ofNat {P}")
    s = s.replace("sh_fourteen", "sh_fifteen")
    s = s.replace("fourteen", "fifteen")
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

# ---------------------------------------------------------------- head of the body
s = sl(128, 135)
if P != 29:
    s = rep(s, [("Fermat.TwentyNine.Fourteen", "Fermat.ThirtyOne.Fifteen")])
w(s)

# ---------------------------------------------------------------- (1), (2): lists
for i in I:
    w(f"theorem zsmul_x{i} (m : ℤ) (x : {RN}) : (m • x).x{i} = m * x.x{i} := by")
    w(f"  rw [zsmul_eq_mul, intCast_mul_x{i}]")
w("")
w(f"/-- The {WORD[N]} components of a number, as a `ℤ`-linear bijection. -/")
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

/-- The {WORD[N]} basis numbers, as a list. -/""")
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
s = names(sl(235, 300))
if P != 29:
    s = rep(s, [("27 on the diagonal", f"{P - 2} on the diagonal"),
                ("then 27 else -2", f"then {P - 2} else -2"),
                ("`(1, 29, …, 29)`", f"`(1, {P}, …, {P})`"),
                ("then 1 else 29)", f"then 1 else {P})"),
                ("29 ^ 13", f"{P} ^ {N - 1}")])
w(s)
w("")

# ---------------------------------------------------------------- (4)
s = names(sl(302, 351))
if P != 29:
    s = rep(s, [("m ^ 14", f"m ^ {N}"),
                ("  invFun x := sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh (sh x))))))))))))",
                 "  invFun x := " + "sh (" * (N - 2) + "sh x" + ")" * (N - 2)),
                ("detMul x ^ 14 = Nm x ^ 14", f"detMul x ^ {N} = Nm x ^ {N}"),
                ("""(The degree is even, so
the fifteenth powers do not give the sign; the absolute value is what the general theorem asks
for.) -/""", """(The degree is odd, so
the two are even equal; the absolute value is what the general theorem asks for.) -/""")])
w(s)
w("")

# ---------------------------------------------------------------- (5), (6)
s = names(sl(353, 370))
if P != 29:
    s = rep(s, [("((14 : ℕ) : ℤ) ^ 14 ≤ B15 x x ^ 14", f"(({N} : ℕ) : ℤ) ^ {N} ≤ B15 x x ^ {N}"),
                ("((14 : ℕ) : ℤ) ^ 14 * 3 ^ (14 * (14 - 1) / 2)",
                 f"(({N} : ℕ) : ℤ) ^ {N} * 3 ^ ({N} * ({N} - 1) / 2)"),
                ("4 ^ (14 * (14 - 1) / 2)", f"4 ^ ({N} * ({N} - 1) / 2)"),
                ("14702908", str(BOUND)), ("14702909", str(BOUND + 1))])
w(s)
w("")

# ---------------------------------------------------------------- (7a), (7b)
s = names(sl(372, 512))
if P != 29:
    s = rep(s, [("modulo 29", f"modulo {P}")])
    assert "29" not in s and "14" not in s and "28" not in s, re.findall(r".*(?:29|14|28).*", s)
w(s)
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
if P != 29:
    assert "29" not in s and "14" not in s and "28" not in s
w(s)
w("")

# ---------------------------------------------------------------- (7e) head
s = sl(605, 613)
if P != 29:
    s = rep(s, [("if moreover `τ_15 = τ_14` it has `τ_(29−k) = τ_k`",
                 f"if moreover `τ_{N + 1} = τ_{N}` it has `τ_({P}−k) = τ_k`"),
                ("`1 + τ_1 + … + τ_14 = 0`", f"`1 + τ_1 + … + τ_{N} = 0`")])
w(s)
w("")

# ---------------------------------------------------------------- (7e) body
m_terms = []
f_coeff = {k: [] for k in range(N + 1, P)}
for a in range(1, N + 1):
    for b in range(a, N + 1):
        i, j = IDX[a], IDX[b]
        co = f'p{i} * q{i}' if a == b else f'(p{i} * q{j} + p{j} * q{i})'
        m_terms.append((f'm{a}_{b}', f'τ {b} * τ {a} = τ {a + b} + τ {b - a}', f'hmul {a} {b - a}',
                        co))
for i in I:
    for j in I:
        if E[i] + E[j] >= N + 1:
            f_coeff[E[i] + E[j]].append(f'p{i} * q{j}')
w(sl(615, 651))
w(f'''/-- If the sequence turns round between the {ORD[N]} and the {ORD[N + 1]} term, it runs backwards
from there: `τ_({P}−k) = τ_k`. -/
theorem tauSeq_fold {{A : Type*}} [CommRing A] (r : A) (f{N + 1} : tauSeq r {N + 1} = tauSeq r {N}) :''')
w(wrap('    ' + ' ∧ '.join(f'tauSeq r {k} = tauSeq r {P - k}' for k in range(N + 2, P)) + ' := by',
       6, '∧'))
for k in range(3, P):
    w(f'  have r{k} : tauSeq r {k} = r * tauSeq r {k - 1} - tauSeq r {k - 2} := rfl')
w(f'  have f{N + 2} : tauSeq r {N + 2} = tauSeq r {N - 1} := by '
  f'linear_combination r{N + 2} - r{N + 1} + r * f{N + 1} + f{N + 1}')
for k in range(N + 3, P):
    w(f'  have f{k} : tauSeq r {k} = tauSeq r {P - k} := by')
    w(f'    linear_combination r{k} - r{P + 2 - k} + r * f{k - 1} - f{k - 2}')
w(wrap(f'  exact ⟨{", ".join(f"f{k}" for k in range(N + 2, P))}⟩', 4))
tnames = ', '.join('`t' + str(E[i]).translate(SUBS) + '`' for i in I)
w(wrap(f'''
/-- The map `t_k ↦ τ k` on the {WORD[N]} components, which belong to {tnames} in this order. -/''',
       0))
w(f'def phi {{A : Type*}} [CommRing A] (τ : ℕ → A) (x : {RN}) : A :=')
w(wrap('  ' + ' + '.join(f'x.x{i} * τ {E[i]}' for i in I), 4, '+'))
sum_tau = '1 + ' + ' + '.join(f'τ {k}' for k in range(1, N + 1)) + ' = 0'
w('''
theorem phi_zero {A : Type*} [CommRing A] (τ : ℕ → A) : phi τ 0 = 0 := by''')
w(wrap('  simp only [phi, ' + ', '.join(f'zero_x{i}' for i in I) +
       ', Int.cast_zero, zero_mul, add_zero]', 4))
w(f'''
theorem phi_add {{A : Type*}} [CommRing A] (τ : ℕ → A) (x y : {RN}) :
    phi τ (x + y) = phi τ x + phi τ y := by''')
w(wrap('  simp only [phi, ' + ', '.join(f'add_x{i}' for i in I) + ']', 4))
w(f'''  push_cast
  ring

/-- `phi` sends one to one, because one is `−t₁ − … − t{str(N).translate(SUBS)}`. -/
theorem phi_one {{A : Type*}} [CommRing A] (τ : ℕ → A)''')
w(wrap(f'    (hsum : {sum_tau}) : phi τ 1 = 1 := by', 6, '+'))
w(wrap('  simp only [phi, ' + ', '.join(f'one_x{i}' for i in I) + ']', 4))
w(f'''  push_cast
  linear_combination -hsum

/-- **`phi` respects products.** The difference `phi (x * y) − phi x * phi y` is a combination,
with the products of a component of `x` and a component of `y` as coefficients, of the {N * (N + 1) // 2}
relations `τ_a·τ_b = τ_(a+b) + τ_(b−a)` (`1 ≤ a ≤ b ≤ {N}`), of the relations `τ_k = τ_({P}−k)`,
of `τ_0 = 2` and of `1 + τ_1 + … + τ_{N} = 0`. (The combination was written by a script, as the
one for eleven components in `Fermat/TwentyThree/Eleven/Units.lean`.) -/
theorem phi_mul {{A : Type*}} [CommRing A] (τ : ℕ → A) (h0 : τ 0 = 2)
    (hmul : ∀ b d : ℕ, τ (d + b) * τ b = τ (d + b + b) + τ d)''')
w(wrap('    ' + ' '.join(f'(f{k} : τ {k} = τ {P - k})' for k in range(N + 1, P)), 4, ' '))
w(wrap(f'    (hsum : {sum_tau}) (x y : {RN}) :', 6, '+'))
w('    phi τ (x * y) = phi τ x * phi τ y := by')
for name, stmt, prf, co in m_terms:
    w(f'  have {name} : {stmt} := {prf}')
w(f'  obtain ⟨{", ".join(f"a{i}" for i in I)}⟩ := x')
w(f'  obtain ⟨{", ".join(f"b{i}" for i in I)}⟩ := y')
w(wrap('  simp only [phi, ' + ', '.join(f'mul_x{i}' for i in I) + ']', 4))
w('  push_cast')
for i in I:
    w(f'  generalize ((a{i} : ℤ) : A) = p{i}')
for i in I:
    w(f'  generalize ((b{i} : ℤ) : A) = q{i}')
sq = '(' + ' + '.join(f'p{i} * q{i}' for i in I) + ')'
lc = ('-' + ' - '.join(f'{co} * {name}' for name, stmt, prf, co in m_terms) + ' - ' +
      ' - '.join(f'({" + ".join(f_coeff[k])}) * f{k}' for k in range(N + 1, P)) +
      f' - 2 * {sq} * hsum - {sq} * h0')
w(wrap('  linear_combination ' + lc, 4))
w(f'''
/-- **The ring homomorphism that sends `t₁` to `r`**, for `r` with `τ_{N + 1} = τ_{N}` and
`1 + τ_1 + … + τ_{N} = 0`. -/
def phiHom {{A : Type*}} [CommRing A] (r : A) (f{N + 1} : tauSeq r {N + 1} = tauSeq r {N})''')
sum_seq = '1 + ' + ' + '.join(f'tauSeq r {k}' for k in range(1, N + 1)) + ' = 0'
w(wrap(f'    (hsum : {sum_seq}) : {RN} →+* A where', 6, '+'))
w('''  toFun := phi (tauSeq r)
  map_one' := phi_one _ hsum
  map_mul' := by''')
fs = ' '.join(f'f{k}' for k in range(N + 2, P))
w(wrap(f'    obtain ⟨{", ".join(f"f{k}" for k in range(N + 2, P))}⟩ := tauSeq_fold r f{N + 1}', 6))
w(wrap(f'    exact phi_mul _ (tauSeq_zero r) (tauSeq_mul r) f{N + 1} {fs} hsum', 6))
w('''  map_zero' := phi_zero _
  map_add' := phi_add _
''')

# ---------------------------------------------------------------- (7f) the middle digit
s = names(sl(955, 1071))
if P != 29:
    s = rep(s, [
        # rval_le, dot_le, mid_aux, mid_eq: the coefficients are below 2^28 now
        ("(∀ a ∈ as, a < 2 ^ 24) →\n    2 ^ 40 * rval as ≤ 2 ^ 25 * (2 ^ 40) ^ as.length",
         "(∀ a ∈ as, a < 2 ^ 28) →\n    2 ^ 40 * rval as ≤ 2 ^ 29 * (2 ^ 40) ^ as.length"),
        ("have ha : a < 2 ^ 24 :=", "have ha : a < 2 ^ 28 :="),
        ("a * (2 ^ 40) ^ as.length ≤ 2 ^ 24 * (2 ^ 40) ^ as.length",
         "a * (2 ^ 40) ^ as.length ≤ 2 ^ 28 * (2 ^ 40) ^ as.length"),
        ("(∀ y ∈ ys, y ≤ 15) → (∀ a ∈ as, a < 2 ^ 24) →\n    dot ys as ≤ 15 * 2 ^ 24 * as.length",
         "(∀ y ∈ ys, y ≤ 15) → (∀ a ∈ as, a < 2 ^ 28) →\n    dot ys as ≤ 15 * 2 ^ 28 * as.length"),
        ("have h1 : y * a ≤ 15 * 2 ^ 24 :=", "have h1 : y * a ≤ 15 * 2 ^ 28 :="),
        ("`y_i` at most 15 and the `a_i` below `2^24`)", "`y_i` at most 15 and the `a_i` below `2^28`)"),
        ("    (∀ a ∈ as, a < 2 ^ 24) → ∃ L H : ℕ,", "    (∀ a ∈ as, a < 2 ^ 28) → ∃ L H : ℕ,"),
        ("      L ≤ 2 ^ 29 * as.length * (2 ^ 40) ^ as.length",
         "      L ≤ 2 ^ 33 * as.length * (2 ^ 40) ^ as.length"),
        ("2 ^ 40 * y * (2 ^ 40 * rval as) ≤ 2 ^ 40 * 15 * (2 ^ 25 * (2 ^ 40) ^ as.length)",
         "2 ^ 40 * y * (2 ^ 40 * rval as) ≤ 2 ^ 40 * 15 * (2 ^ 29 * (2 ^ 40) ^ as.length)"),
        ("""      have e1 : 2 ^ 40 * 15 * (2 ^ 25 * (2 ^ 40) ^ as.length) +
          2 ^ 40 * (2 ^ 29 * as.length * (2 ^ 40) ^ as.length) =
          (15 * 2 ^ 25 + 2 ^ 29 * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring
      have e2 : 2 ^ 29 * (as.length + 1) * ((2 ^ 40) ^ as.length * 2 ^ 40) =
          (2 ^ 29 + 2 ^ 29 * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring""",
         """      have e1 : 2 ^ 40 * 15 * (2 ^ 29 * (2 ^ 40) ^ as.length) +
          2 ^ 40 * (2 ^ 33 * as.length * (2 ^ 40) ^ as.length) =
          (15 * 2 ^ 29 + 2 ^ 33 * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring
      have e2 : 2 ^ 33 * (as.length + 1) * ((2 ^ 40) ^ as.length * 2 ^ 40) =
          (2 ^ 33 + 2 ^ 33 * as.length) * (2 ^ 40 * (2 ^ 40) ^ as.length) := by ring"""),
        ("""/-- **The middle digit.** For fifteen digits `y_i ≤ 15` and fifteen coefficients `a_i < 2^24`,
the digit number 13, to the base `2^40`, of the product of `Σ y_i·2^(40i)` and
`Σ a_i·2^(40(13−i))` is `Σ y_i·a_i`. -/
theorem mid_eq (ys as : List ℕ) (hl : ys.length = 14) (hl' : as.length = 14)
    (hy : ∀ y ∈ ys, y ≤ 15) (ha : ∀ a ∈ as, a < 2 ^ 24) :""",
         """/-- **The middle digit.** For fifteen digits `y_i ≤ 15` and fifteen coefficients `a_i < 2^28`,
the digit number 14, to the base `2^40`, of the product of `Σ y_i·2^(40i)` and
`Σ a_i·2^(40(14−i))` is `Σ y_i·a_i`. -/
theorem mid_eq (ys as : List ℕ) (hl : ys.length = 15) (hl' : as.length = 15)
    (hy : ∀ y ∈ ys, y ≤ 15) (ha : ∀ a ∈ as, a < 2 ^ 28) :"""),
        ("have hL' : L < (2 ^ 40) ^ 15 :=", "have hL' : L < (2 ^ 40) ^ 16 :="),
        ("have e0 : (2 : ℕ) ^ 520 = (2 ^ 40) ^ 13 :=", "have e0 : (2 : ℕ) ^ 560 = (2 ^ 40) ^ 14 :="),
        ("""  have e1 : zval ys * rval as / (2 ^ 40) ^ 13 =
      (2 ^ 40) ^ 2 * (zval ys * rval as) / ((2 ^ 40) ^ 2 * (2 ^ 40) ^ 13) :=""",
         """  have e1 : zval ys * rval as / (2 ^ 40) ^ 14 =
      (2 ^ 40) ^ 2 * (zval ys * rval as) / ((2 ^ 40) ^ 2 * (2 ^ 40) ^ 14) :="""),
        ("have e2 : zval ys * rval as / 2 ^ 520 =", "have e2 : zval ys * rval as / 2 ^ 560 ="),
        ("""      show L + (2 ^ 40) ^ (14 + 1) * dot ys as + (2 ^ 40) ^ (14 + 2) * H =
        L + (2 ^ 40) ^ 15 * (dot ys as + 2 ^ 40 * H) by ring,""",
         """      show L + (2 ^ 40) ^ (15 + 1) * dot ys as + (2 ^ 40) ^ (15 + 2) * H =
        L + (2 ^ 40) ^ 16 * (dot ys as + 2 ^ 40 * H) by ring,"""),
    ])
w(s)
w("")

# ---------------------------------------------------------------- the stored number
w(f"""/-! #### The stored number and its digits -/

/-- The {WORD[N]} hexadecimal digits of `Y`. -/
def digs (Y : ℕ) : List ℕ :=""")
w(wrapi("  [", [f"dig{i} Y" for i in I], ", ", "]", 4, 96))
w("""
theorem digs_le (Y : ℕ) : ∀ y ∈ digs Y, y ≤ 15 := by
  intro y hy
  simp only [digs, List.mem_cons, List.not_mem_nil, or_false] at hy""")
w(f"  rcases hy with {' | '.join(['h'] * N)} <;> rw [h] <;>")
w(f"""    exact Nat.and_le_right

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
s = names(sl(1116, 1164))
if P != 29:
    s = rep(s, [("`t₁ + … + t₁₄ = −1`", "`t₁ + … + t₁₅ = −1`"),
                ("  (List.range 14).map fun i => R / (2 ^ 40) ^ (13 - i) % 2 ^ 40",
                 "  (List.range 15).map fun i => R / (2 ^ 40) ^ (14 - i) % 2 ^ 40"),
                ("they are below `2^24`", "they are below `2^28`"),
                ("`t₁, …, t₁₄`. For", "`t₁, …, t₁₅`. For"),
                ("(∀ a ∈ unpack R, a < 2 ^ 24) ∧", "(∀ a ∈ unpack R, a < 2 ^ 28) ∧")])
    assert "14" not in s.replace("(14 - i)", "") and "13" not in s and "24" not in s
w(s)
w("")

# ---------------------------------------------------------------- map_prodConj … aux
cz = ", ".join(f"conjs_{NUMW[j]}" for j in I)
w(f"""/-- The product of the values of a homomorphism at the {WORD[N]} conjugates is its value at the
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
{WORD[N]} values. -/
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

/-- The {WORD[N]} packed rows modulo `auxM{a}`. -/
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
s = names(sl(1252, 1319))
if P != 29:
    s = rep(s, [("((Nat.mul 29 (sumSq Y) + 896 : ℕ) : ℤ)", "((Nat.mul 31 (sumSq Y) + 960 : ℕ) : ℤ)"),
                ("14 ^ 14", "15 ^ 15"), ("(14 : ℤ) ^ 14", "(15 : ℤ) ^ 15"),
                ("16777216", "268435456"),
                ("(h : traceOf Y ^ 14 < traceLim)", "(h : traceOf Y ^ 15 < traceLim)"),
                ("have h2 : T (numOf Y) ^ 14 ≤ (traceOf Y : ℤ) ^ 14 :=",
                 "have h2 : T (numOf Y) ^ 15 ≤ (traceOf Y : ℤ) ^ 15 :="),
                ("pow_le_pow_left₀ (T_nonneg _) (T_numOf_le Y) 14",
                 "pow_le_pow_left₀ (T_nonneg _) (T_numOf_le Y) 15"),
                ("have h3 : (traceOf Y : ℤ) ^ 14 <", "have h3 : (traceOf Y : ℤ) ^ 15 <"),
                ("minus `2^24`", "minus `2^28`"), ("`s < 2^24`", "`s < 2^28`")])
    assert not re.search(r"\b(14|13|24|29)\b", s), re.findall(r".*\b(?:14|13|24|29)\b.*", s)
w(s)
w("")

# ---------------------------------------------------------------- (7g)
s = names(sl(1321, 1426))
if P != 29:
    s = rep(s, [("`PrimeTab01.lean`", "`PrimeTab001.lean`"),
                ("3834", str(SQ)), ("14,702,908", commas(BOUND)), ("14702908", str(BOUND)),
                ("14702909", str(BOUND + 1)),
                ("modulo 29", "modulo 31"), ("68,077 entries", f"{NPRIMES} entries"),
                ("Below `29·133`", f"Below `31·{SMALLJ}`"),
                ("(hmod : q % 29 = 1 ∨ q % 29 = 28)", "(hmod : q % 31 = 1 ∨ q % 31 = 30)"),
                ("q / 29 < 133", f"q / 31 < {SMALLJ}"),
                ("small_ok ⟨q / 29, hj⟩", "small_ok ⟨q / 31, hj⟩"),
                ("have e : 29 * (q / 29) + 1 = q", "have e : 31 * (q / 31) + 1 = q"),
                ("have e : 29 * (q / 29) + 28 = q", "have e : 31 * (q / 31) + 30 = q"),
                ("cover (q / 29)", "cover (q / 31)"),
                ("(hf' : f ≤ 23)", f"(hf' : f ≤ {LOGB - 1})"),
                ("(hmod : q ^ f % 29 = 1 ∨ q ^ f % 29 = 28)", "(hmod : q ^ f % 31 = 1 ∨ q ^ f % 31 = 30)"),
                ("(Nat.beq (q ^ f % 29) 1 || Nat.beq (q ^ f % 29) 28)",
                 "(Nat.beq (q ^ f % 31) 1 || Nat.beq (q ^ f % 31) 30)")])
    assert not re.search(r"\b(14|13|24|29|28|23|133)\b", s), \
        re.findall(r".*\b(?:14|13|24|29|28|23|133)\b.*", s)
w(s)
w("")

# ---------------------------------------------------------------- specOK_of_lt
nblocks = (SQ + 1 + 499) // 500
w(f"""/-- The {NUMW[nblocks] if nblocks < 16 else nblocks} checks `spec_ok_0`, …, `spec_ok_{nblocks - 1}` together. -/
theorem specOK_of_lt {{q : ℕ}} (h : q < {SQ + 1}) : specOK q = true := by
  have key : ∀ b n : ℕ, (∀ i : Fin n, specOK (i.val + b) = true) → b ≤ q → q < b + n →
      specOK q = true := by
    intro b n hb h1 h2
    have h3 := hb ⟨q - b, by omega⟩
    rwa [show q - b + b = q by omega] at h3
  rcases lt_or_ge q 500 with h0 | h0
  · exact key 0 500 spec_ok_0 (by omega) (by omega)""")
for k in range(1, nblocks - 1):
    w(f"  rcases lt_or_ge q {500 * (k + 1)} with h{k} | h{k}")
    w(f"  · exact key {500 * k} 500 spec_ok_{k} h{k - 1} (by omega)")
w(f"  · exact key {500 * (nblocks - 1)} {SQ + 1 - 500 * (nblocks - 1)} spec_ok_{nblocks - 1} "
  f"h{nblocks - 2} (by omega)")
w("")

# ---------------------------------------------------------------- the rest
s = names(sl(1451, 1547))
if P != 29:
    s = rep(s, [("14,702,908", commas(BOUND)), ("14702908", str(BOUND)),
                ("modulo 29", "modulo 31"), ("the 42 entries", f"the {NSPEC} entries"),
                ("`q ≤ 3834`", f"`q ≤ {SQ}`"), ("3835", str(SQ + 1)),
                ("(hmod : q ^ f % 29 = 1 ∨ q ^ f % 29 = 28)", "(hmod : q ^ f % 31 = 1 ∨ q ^ f % 31 = 30)"),
                ("(hq1 : ¬(q % 29 = 1 ∨ q % 29 = 28))", "(hq1 : ¬(q % 31 = 1 ∨ q % 31 = 30))"),
                ("hf23", f"hf{LOGB - 1}"), (f"f ≤ 23", f"f ≤ {LOGB - 1}"),
                ("have h1 : 2 ^ 24 ≤ 2 ^ f", f"have h1 : 2 ^ {LOGB} ≤ 2 ^ f"),
                ("Fin.ofNat 31 P.cardQuot = 28", "Fin.ofNat 31 P.cardQuot = 30"),
                ("P.cardQuot % 29 = 1 ∨ P.cardQuot % 29 = 28", "P.cardQuot % 31 = 1 ∨ P.cardQuot % 31 = 30"),
                ("by_cases hq1 : q % 29 = 1 ∨ q % 29 = 28", "by_cases hq1 : q % 31 = 1 ∨ q % 31 = 30"),
                ("`t_1 − t_k` divides 29, so 29 is in the ideal, and so is a number of norm 29",
                 "`t_1 − t_k` divides 31, so 31 is in the ideal, and so is a number of norm 31"),
                ("h29'", "h31'"), ("h29", "h31"), ("P.cardQuot = 29", "P.cardQuot = 31"),
                ("Nat.Prime 29", "Nat.Prime 31"),
                ("Fermat.TwentyNine.Fourteen", "Fermat.ThirtyOne.Fifteen")])
    assert not re.search(r"\b(14|13|24|29|23|133)\b", s), \
        re.findall(r".*\b(?:14|13|24|29|23|133)\b.*", s)
w(s)
body = "\n".join(out) + "\n"
if CHECK:
    model = "\n".join(MODEL[127:])
    print("the model is reproduced" if body == model else "DIFFERENT from the model")
else:
    head = open(os.path.join(ROOT, "tools", "gen_fifteen_principal_head.txt")).read()
    dest = os.path.join(ROOT, "Fermat", "ThirtyOne", "Fifteen", "Principal.lean")
    with open(dest, "w") as fh:
        fh.write(head + body)
    print(f"wrote {dest}: {len((head + body).splitlines())} lines")
