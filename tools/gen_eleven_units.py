#!/usr/bin/env python3
"""Writes Fermat/TwentyThree/Eleven/Units.lean: what the descent at 23 needs about the units
of the numbers with eleven components, without a list of all units.

    python3 tools/gen_eleven_units.py [output file]

The constants are computed here with the class `Real` of experiments/path_x_real.py, exactly
(whole numbers), and compared with what experiments/path_y_saturation.py 23 prints: the ten
units `η_k` and their inverses, the reducing unit `s`, its conjugates as words in the `η_k`,
the numbers `D(d)`, the ten characters modulo 47 with the table `A` of exponents and its
inverse `B` modulo 23, and the combination that proves that a character respects products.
The generated file checks all of them again inside Lean.
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "experiments"))
from path_x_real import Real

P = 23
N = 11
Q = 47
R = Real(P)
E = R.EXP
assert R.g == 5 and E == [1, 5, 2, 10, 4, 3, 8, 6, 7, 11, 9]
I = range(N)
KS = list(range(2, N + 1))          # the units eta_2 .. eta_11

# --- data ----------------------------------------------------------------------------------
ETA = {k: R.eta(k) for k in KS}
ETAI = {k: R.inverse(ETA[k]) for k in KS}
for k in KS:
    assert R.mul(ETA[k], ETAI[k]) == R.ONE

# the reducing unit and its conjugates as words (printed by path_y_saturation.py 23)
S_EXP = (2, 2, 0, -1, -3, -1, 1, 1, 0, -1)
WORDS = [(+1, (2, 2, 0, -1, -3, -1, 1, 1, 0, -1)),
         (-1, (-1, 0, 0, 0, 1, -3, 2, -1, 2, -1)),
         (-1, (0, 0, 2, 1, 2, 1, 0, -1, -1, -3)),
         (-1, (1, 2, -1, -1, 0, 2, 0, -3, 0, 1)),
         (-1, (-1, -1, 0, -1, 0, 0, 2, 1, 1, 2)),
         (-1, (-1, 0, 1, -3, 2, 0, -1, 2, -1, 0)),
         (-1, (-3, 1, -1, 1, -1, 2, 0, 0, -1, 0)),
         (-1, (1, -1, -1, 2, 0, -1, 1, 0, -3, 2)),
         (-1, (2, -1, -3, 0, 1, 0, -1, 2, 1, -1)),
         (+1, (0, -3, 1, 0, -1, 1, -1, -1, 2, 0)),
         (-1, (0, 1, 2, 2, -1, -1, -3, 0, 0, 1))]


def word(sign, e):
    u = R.ONE
    for k, a in zip(KS, e):
        g = ETA[k] if a >= 0 else ETAI[k]
        for _ in range(abs(a)):
            u = R.mul(u, g)
    return R.scal(sign, u)


S0 = word(*WORDS[0])
assert S0 == (54, 705, 199, 117, 580, 393, 491, 732, 653, 14, 293) and R.T(S0) == 17866375
SJ = [R.sh(S0, j) for j in I]
for j in I:
    assert word(*WORDS[j]) == SJ[j]
D = [R.T(R.mul(S0, SJ[d])) - R.T(S0) for d in I]
assert D == [319207210059516, -1667046, -8276004, -6188087, -2233536, -7109835, -7109835,
             -2233536, -6188087, -8276004, -1667046]
C0 = min(-x for x in D[1:])
assert C0 == 1667046
BOUND = N * (D[0] + C0) // C0
assert BOUND == 2106288206 and C0 * (BOUND + 1) > N * (D[0] + C0)
SMALL = BOUND // N
assert SMALL == 191480746 and N * (SMALL + 1) > BOUND

# the characters modulo 47
RS = [16, 19, 6, 30, 4, 34, 23, 5, 10, 14]
Z, ZI, DQ = 4, 12, 2
assert (Q - 1) == P * DQ and Z * ZI % Q == 1 and Z != 1 and pow(Z, P, Q) == 1
A = [[4, 11, 18, 19, 8, 10, 1, 9, 21, 15], [14, 4, 20, 17, 11, 5, 6, 15, 7, 19],
     [20, 21, 4, 13, 8, 16, 12, 7, 22, 10], [6, 20, 15, 16, 5, 1, 14, 3, 13, 9],
     [2, 5, 15, 8, 14, 19, 12, 4, 22, 13], [7, 11, 15, 2, 13, 10, 19, 16, 1, 3],
     [22, 17, 9, 5, 8, 1, 11, 21, 13, 14], [9, 22, 8, 7, 3, 20, 18, 10, 14, 17],
     [10, 9, 12, 14, 15, 22, 2, 6, 18, 1], [13, 12, 10, 20, 11, 2, 17, 6, 3, 21]]
B = [[0, 2, 6, 2, 7, 20, 7, 6, 4, 17], [10, 22, 0, 13, 18, 20, 16, 16, 18, 22],
     [2, 2, 20, 6, 17, 0, 4, 7, 7, 6], [20, 0, 18, 10, 16, 22, 13, 22, 16, 18],
     [12, 3, 10, 6, 12, 13, 8, 6, 8, 13], [4, 5, 21, 2, 18, 0, 15, 5, 4, 21],
     [0, 4, 21, 5, 4, 21, 5, 2, 15, 18], [1, 21, 19, 1, 17, 19, 0, 11, 14, 17],
     [3, 13, 2, 2, 21, 3, 19, 16, 19, 21], [14, 17, 1, 17, 1, 11, 19, 19, 0, 21]]


def tau_seq(r, m):
    t = [2 % Q, r % Q]
    while len(t) <= m:
        t.append((r * t[-1] - t[-2]) % Q)
    return t


ALL_R = [(pow(Z, j, Q) + pow(Z, -j, Q)) % Q for j in range(1, N + 1)]
assert RS == ALL_R[:10]
for r in ALL_R:
    t = tau_seq(r, 12)
    assert t[12] == t[11] and (1 + sum(t[1:12])) % Q == 0
for j, r in enumerate(RS):
    t = tau_seq(r, 12)
    assert t[12] == t[11] and (1 + sum(t[1:12])) % Q == 0
    for ki, k in enumerate(KS):
        v = sum(ETA[k][i] * t[E[i]] for i in I) % Q
        assert pow(v, DQ, Q) == pow(Z, A[j][ki], Q)
for i in range(10):
    for k in range(10):
        assert (sum(B[i][j] * A[j][k] for j in range(10)) - (1 if i == k else 0)) % P == 0

# the combination of `phi_mul`: which relations, with which coefficients
IDX = {k: i for i, k in enumerate(E)}
m_terms = []                       # (name, proof, coefficient)
f_coeff = {k: [] for k in range(12, 23)}
for a in range(1, N + 1):
    for b in range(a, N + 1):      # the relation tau_b * tau_a = tau_(a+b) + tau_(b-a)
        i, j = IDX[a], IDX[b]
        co = f'p{i} * q{i}' if a == b else f'(p{i} * q{j} + p{j} * q{i})'
        m_terms.append((f'm{a}_{b}', f'τ {b} * τ {a} = τ {a + b} + τ {b - a}',
                        f'hmul {a} {b - a}', co))
for i in I:
    for j in I:
        if E[i] + E[j] >= 12:
            f_coeff[E[i] + E[j]].append(f'p{i} * q{j}')

# check of the combination on random values (tau as free numbers is not possible, so the
# bookkeeping is checked: the product rule of `Real.mul` against the relations)
import random
random.seed(23)
for _ in range(20):
    x = tuple(random.randint(-9, 9) for _ in I)
    y = tuple(random.randint(-9, 9) for _ in I)
    acc = {k: 0 for k in range(0, 23)}
    for i in I:
        for j in I:
            acc[E[i] + E[j]] += x[i] * y[j]
            acc[abs(E[i] - E[j])] += x[i] * y[j]
    for k in range(12, 23):
        acc[23 - k] += acc[k]
    sq = sum(x[i] * y[i] for i in I)
    assert acc[0] == sq
    z = R.mul(x, y)
    assert all(z[IDX[k]] == acc[k] - 2 * sq for k in range(1, 12))

# --- writing -------------------------------------------------------------------------------
NB = "\x00"


def cut(s, ops, top=False):
    """Cuts s after every ` op` (op one of the characters of ops, between spaces; with `top`
    only outside all brackets); with ops == " ", at the spaces outside all brackets."""
    out, depth, start, i = [], 0, 0, 0
    while i < len(s):
        ch = s[i]
        if ch in "([⟨{":
            depth += 1
        elif ch in ")]⟩}":
            depth -= 1
        elif ch == " ":
            if ops == " ":
                if depth == 0:
                    out.append(s[start:i])
                    start = i + 1
            elif (i + 2 < len(s) and s[i + 1] in ops and s[i + 2] == " "
                  and (depth == 0 or not top)):
                out.append(s[start:i + 2])
                start = i + 3
                i += 2
        i += 1
    out.append(s[start:])
    return out


def wrap(s, indent, ops=None, width=100):
    """Breaks s into lines of at most `width` characters; continuation lines get `indent`
    spaces. Without `ops`: at spaces, but a line never starts with an operator and never
    breaks at `^`. With `ops`: only after these operators (a piece that is still too long is
    cut after its outermost `*`, and continued two spaces further in); with ops == " ": only
    at spaces outside all brackets."""
    if ops is None:
        out = []
        s = s.replace(" ^ ", f"{NB}^{NB}")
        for op in "+*-∧=":
            s = s.replace(f" {op} ", f"{NB}{op} ")
        for para in s.split("\n"):
            lead = len(para) - len(para.lstrip(" "))
            words = para.strip(" ").split(" ")
            cur = " " * lead + words[0]
            for w in words[1:]:
                if len(cur) + 1 + len(w) > width:
                    out.append(cur)
                    cur = " " * indent + w
                else:
                    cur += " " + w
            out.append(cur)
        return "\n".join(out).replace(NB, " ")
    lead = len(s) - len(s.lstrip(" "))
    pieces = []
    for c in cut(s.strip(" "), ops):
        if indent + len(c) > width:
            sub = cut(c, "*", top=True)
            pieces += [(sub[0], 0)] + [(x, 2) for x in sub[1:]]
        else:
            pieces.append((c, 0))
    out, cur = [], " " * lead + pieces[0][0]
    for c, extra in pieces[1:]:
        if len(cur) + 1 + len(c) > width or extra:
            out.append(cur)
            cur = " " * (indent + extra) + c
        else:
            cur += " " + c
    out.append(cur)
    return "\n".join(out)


def tup(x):
    return "⟨" + ", ".join(str(a) for a in x) + "⟩"


def shs(x, d):
    """`sh` applied d times to the term x."""
    if d == 0:
        return x
    return "sh (" * (d - 1) + "sh " + x + ")" * (d - 1)


def par(s, d):
    """A term in argument position."""
    return s if d == 0 else f"({s})"


def lit(c):
    return f"({c})" if c < 0 else str(c)


SUB = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
SUP = str.maketrans("0123456789-", "⁰¹²³⁴⁵⁶⁷⁸⁹⁻")


def eta_reading(k):
    ks = list(range(k - 1, 0, -2))[::-1]
    return " + ".join((["1"] if k % 2 == 1 else []) + [f"t{a}" for a in ks])


def eta_reading_doc(k):
    ks = list(range(k - 1, 0, -2))[::-1]
    return " + ".join((["1"] if k % 2 == 1 else []) + [f"t{str(a).translate(SUB)}" for a in ks])


def word_doc(sign, e):
    fs = [f"η{str(k).translate(SUB)}" + ("" if a == 1 else str(a).translate(SUP))
          for k, a in zip(KS, e) if a != 0]
    return ("−" if sign < 0 else "") + "·".join(fs)


o = []
w = o.append

w(f'''import Fermat.Kummer.Saturation
import Fermat.TwentyThree.Eleven.Basic

/-!
# The units of the numbers with eleven components: what the descent needs

Generated by `tools/gen_eleven_units.py`; change the generator, not this file.

The numbers are the 11-tuples of integers of `Fermat/TwentyThree/Eleven/Basic.lean`. Everything
in this file is built from whole numbers only: `ℤ`, `ℕ`, the 11-tuples, the group of 11-tuples
that have an inverse, and the whole numbers modulo 47 (`ZMod 47`, in one section). No real
numbers, no number fields, no polynomials, no logarithms.

## What is proved, and what is not

For 13, 17 and 19 the companion of this file proves that every unit is a signed product of
powers of the "circular" units `η_k` (`unit_eq` in `Fermat/Nineteen/Nine/Units.lean`), with a
search by the kernel through all small numbers. **This file does not prove that for 23**: there
is no list of all units here and no search. It proves three weaker facts about the subgroup

    C = {{ ± η₂^a₂ · η₃^a₃ ⋯ η₁₁^a₁₁ }}

of the known units (`C`, `mem_C_iff`), where, in the usual reading,
`η_k = (ζ^k − ζ^(−k)) / (ζ − ζ⁻¹) = ζ^(k−1) + ζ^(k−3) + … + ζ^(−(k−1))`:

* `htors`: **every unit has a positive power in `C`**;
* `hsat`: **an element of `C` that is the 23rd power of a unit is the 23rd power of an element
  of `C`**;
* `hroot`: **`1` is the only unit whose 23rd power is `1`**.

With the logarithm lemma on `C` (`hlog`, in `Kummer.lean`) these give the lemma on units by
`Fermat.Kummer.Saturation.kummer_of_saturated`, and that lemma is all the descent uses of the
units.

All three are classical. In the usual language the first says that the circular units have
finite index in the units of the real field of the 23rd roots of unity, and the second that
this index is prime to 23. (Recalled, not proved and not used here: the index is the class
number of that field, which is 1, so `C` is in fact the whole group of units.) Whether `C` is
the whole group of units is left open by this file: it proves only what the descent needs.

## How

**One reducing unit** (`reduction_identity`, `T_mul_T_le`). `T x` is the sum of the eleven
conjugates of `x²` (`tr_sq`), so for any `s`, with `σ` the conjugation `sh`,

    Σ_j [T(u·σ^j s) − T(u)]·T(σ^j s·y) = Σ_d [T(s·σ^d s) − T(s)]·T(u·σ^d y)

(`red_generic`, from `T_mul_T` and `T_shift_sum`: both sides are the same sum of products of
conjugates of `u²`, `s²`, `y²`). For the unit

    s = {word_doc(*WORDS[0])} = {tup(S0)}

the eleven numbers `D(d) = T(s·σ^d s) − T(s)` are negative for `d ≠ 0` (at most `−{C0}`). So
if `u·w = 1` and no conjugate of `s` lowers `T(u)`, the left side with `y = w` is `≥ 0`, and with
`T(u)·T(w) = Σ_d T(u·σ^d w)` and `T(1) = 11` this gives `T(u)·T(w) ≤ {BOUND}`. At 19 eight
reducing units with weights from a linear programme were used, to get a bound small enough for
a search; here any bound will do, and one unit is enough. (`s` was found by
`experiments/path_y_saturation.py`, which also prints the other constants of this file.)

**Finitely many classes** (`exists_small`, `htors`). A unit `w` has `T(w) ≥ 11` (`eleven_le_T`,
from the inequality of the means `amgm` and `Nm w = ±1`). Among the numbers `T(u·c)`, `c ∈ C`,
take the least: no conjugate of `s` lowers it, because the conjugates of `s` are in `C`
(`S0`, …, `S10`: explicit words, the values checked by the kernel). So every class `u·C`
contains a number with `T ≤ {SMALL}`. There are finitely many numbers below a bound
(`finite_T_le`: `x_i² ≤ T(x)`), and the pigeonhole principle
(`Fermat.Kummer.Saturation.exists_pow_mem_of_finite`) gives a power of `u` in `C`.

**Characters modulo 47** (`hsat`). `47 = 2·23 + 1`. For `r` modulo 47 the sequence `τ_0 = 2`,
`τ_1 = r`, `τ_(k+1) = r·τ_k − τ_(k−1)` satisfies `τ_a·τ_b = τ_(a+b) + τ_(a−b)` (`tauSeq_mul`); if
`τ_12 = τ_11` then `τ_(23−k) = τ_k` (`tauSeq_fold`), and if also `1 + τ_1 + … + τ_11 = 0` then
`t_k ↦ τ_k` is a ring homomorphism to the whole numbers modulo 47 (`phi_mul`, `phiHom`; proved
for any commutative ring). The eleven numbers `r = 4^j + 4^(−j)`, `j = 1, …, 11`, qualify
(computed); ten of them are used (`rs`). On units each gives a homomorphism `ψ j` to the units
modulo 47, and `(ψ j u)²` is a power `4^a` of `4`, which has order 23; `a` is `0` modulo 23 when
`u` is a 23rd power. The table `Amat` of these exponents on `η₂, …, η₁₁` (`hA_val`, checked by
computation) is invertible modulo 23 (`Bmat`, `hBA`). So a word in the `η_k` that is a 23rd
power has all exponents divisible by 23 (`Fermat.Kummer.Saturation.saturated_of_characters`).

**No root of one** (`hroot`). `23 = μ¹¹·(unit)` with `μ` of norm 23 (`Basic.lean`). A unit `x`
is congruent to a whole number `k` modulo `μ`; if `x²³ = 1` then `23 ∣ k²³ − 1`, so `23 ∣ k − 1`
(Fermat's little theorem, `twentyThree_dvd_pow_sub`) and `x ≡ 1` modulo `μ`; then `x = 1` by
the binomial theorem (`Fermat.Kummer.Saturation.units_eq_one_of_pow_prime_eq_one`).
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.TwentyThree.Eleven

/-! ### 1. The ten units and the subgroup `C` -/
''')
for k in KS:
    w(f'/-- `η{str(k).translate(SUB)} = {eta_reading_doc(k)}`. -/')
    w(f'def η{k} : R11 := {tup(ETA[k])}')
for k in KS:
    w(f'/-- The inverse of `η{str(k).translate(SUB)}`. -/')
    w(f'def η{k}i : R11 := {tup(ETAI[k])}')
w('')
for k in KS:
    w(f'theorem η{k}_eq : η{k} = {eta_reading(k)} := by decide')
w('')
for k in KS:
    w(f'/-- The unit `η{str(k).translate(SUB)}`. -/')
    w(f'def H{k} : R11ˣ := ⟨η{k}, η{k}i, by decide, by decide⟩')
w('')
for k in KS:
    w(f'@[simp] theorem val_H{k} : (H{k} : R11) = η{k} := rfl')
for k in KS:
    w(f'theorem val_H{k}_inv : ((H{k}⁻¹ : R11ˣ) : R11) = η{k}i := rfl')
Hs = [f'H{k}' for k in KS]
NUM = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine"]
As = [f'a{k}' for k in KS]
w(f'''
/-- The ten known units. -/
def gens : Fin 10 → R11ˣ := ![{", ".join(Hs)}]

/-- **The known units**: the signed products of powers of `η₂, …, η₁₁`. -/
def C : Subgroup R11ˣ := Fermat.Kummer.Saturation.std gens (-1) (by simp)

{chr(10).join(f"theorem gens_{NUM[i]} : gens {i} = H{k} := rfl" for i, k in enumerate(KS))}

/-- A product over ten indices, written out (Mathlib stops at eight). -/
theorem prod_univ_ten {{M : Type*}} [CommMonoid M] (f : Fin 10 → M) :
    ∏ i, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_eight]
  rfl

/-- A word of `Fermat/Kummer/Saturation.lean` in the ten units, written out. -/
theorem word_gens (ε : R11ˣ) (e : Fin 10 → ℤ) :
    Fermat.Kummer.Saturation.word gens ε e =''')
w(wrap('      ε * (' + ' * '.join(f'H{k} ^ e {i}' for i, k in enumerate(KS)) + ') := by', 8))
w(wrap('  rw [Fermat.Kummer.Saturation.word, prod_univ_ten, ' +
       ', '.join(f'gens_{NUM[i]}' for i in range(10)) + ']', 4))
w('''
/-- A signed product of powers of the ten units is in `C`. -/
theorem word_mem_C {ε : R11ˣ} (hε : ε = 1 ∨ ε = -1)''')
w(f'    ({" ".join(As)} : ℤ) :')
w(wrap('    ε * (' + ' * '.join(f'H{k} ^ a{k}' for k in KS) + ') ∈ C := by', 6))
w(f'''  rw [C, Fermat.Kummer.Saturation.mem_std]
  refine ⟨ε, ![{", ".join(As)}], hε, ?_⟩
  rw [word_gens]
  simp only [Matrix.cons_val]

/-- **The elements of `C`**, written out. -/
theorem mem_C_iff (u : R11ˣ) :''')
w(f'    u ∈ C ↔ ∃ (ε : R11ˣ) ({" ".join(As)} : ℤ),')
w(wrap('      (ε = 1 ∨ ε = -1) ∧ u = ε * (' + ' * '.join(f'H{k} ^ a{k}' for k in KS) + ') := by',
       8))
w(f'''  constructor
  · rw [C, Fermat.Kummer.Saturation.mem_std]
    rintro ⟨ε, e, hε, rfl⟩
    exact ⟨ε, {", ".join(f"e {i}" for i in range(10))}, hε, word_gens ε e⟩
  · rintro ⟨ε, {", ".join(As)}, hε, rfl⟩
    exact word_mem_C hε {" ".join(As)}

theorem neg_one_mem_C : (-1 : R11ˣ) ∈ C := Fermat.Kummer.Saturation.sign_mem_std

/-! ### 2. One reducing unit -/

/-- `T (u * s)` under a name of its own. The proofs by linear arithmetic below work with
dozens of numbers of this shape, and must tell them apart without unfolding the rule of
multiplication. -/
def TM (u s : R11) : ℤ := T (u * s)

theorem T_mul_eq (u s : R11) : T (u * s) = TM u s := rfl

/-- The product of two values of the trace form: `T u · T y = Σ_d T (u · σ^d y)`. Both sides are
sums of the 121 products of a conjugate of `u²` with a conjugate of `y²` (`tr_sq`). -/
theorem T_mul_T (u y : R11) :''')
w(wrap('    T u * T y = ' + ' + '.join(f'T (u * {shs("y", d)})' for d in I) + ' := by', 6, '+'))
w('''  apply intCast_injective
  simp only [Int.cast_add, Int.cast_mul, ← tr_sq, map_mul, sh_eleven]
  ring

/-- Moving the conjugations from one pair to the other:
`Σ_j T (u · σ^j s) · T (σ^j v · y) = Σ_d T (s · σ^d v) · T (u · σ^d y)`. Both sides are the sum
of the 1331 products `σ^k u² · σ^(k+j) s² · σ^(l+j) v² · σ^l y²` (`tr_sq`). -/
theorem T_shift_sum (u s v y : R11) :''')
lhs = [f'T (u * {shs("s", j)}) * T ({shs("v", j)} * y)' for j in I]
rhs = [f'T (s * {shs("v", d)}) * T (u * {shs("y", d)})' for d in I]
w(wrap('    ' + ' + '.join(lhs) + ' =', 8, '+'))
w(wrap('      ' + ' + '.join(rhs) + ' := by', 8, '+'))
w('''  apply intCast_injective
  simp only [Int.cast_add, Int.cast_mul, ← tr_sq, map_mul, sh_eleven]
  ring

/-- **A reducing unit against its own conjugates.** For any `s`, with conjugates `s_j = σ^j s`
and the whole numbers `d_k = T (s · σ^k s) − T s`:

    Σ_j [T (u · s_j) − T u] · T (s_j · y) = Σ_k d_k · T (u · σ^k y).

The conjugates and the eleven numbers are parameters, so that for an explicit `s` the two
hypotheses are closed statements, checked by computation. -/''')
ss = [f's{j}' for j in I]
ds = [f'd{j}' for j in I]
w(f'theorem red_generic {{{" ".join(ss)} : R11}}')
w(f'    {{{" ".join(ds)} : ℤ}}')
w(wrap('    (hs : ' + ' ∧ '.join(f's{j + 1} = sh s{j}' for j in range(N - 1)) + ')', 6, '∧'))
w(wrap('    (hd : ' + ' ∧ '.join(f'T (s0 * s{j}) - T s0 = d{j}' for j in I) + ') (u y : R11) :',
       6, '∧'))
w(wrap('    ' + ' + '.join(f'(T (u * s{j}) - T u) * T (s{j} * y)' for j in I) + ' =', 8, '+'))
w(wrap('      ' + ' + '.join(f'd{d} * T (u * {shs("y", d)})' for d in I) + ' := by', 8, '+'))
w(f'''  obtain ⟨{", ".join(["rfl"] * (N - 1))}⟩ := hs
  obtain ⟨{", ".join(["rfl"] * N)}⟩ := hd
  have h1 := T_shift_sum u s0 s0 y
  have h2 := T_mul_T y s0
  have h3 := T_mul_T u y
  simp only [mul_comm y] at h2
  simp only [T_mul_eq] at h1 h2 h3 ⊢
  linear_combination h1 + T u * h2 - T s0 * h3
''')
for j in I:
    doc = (f'The reducing unit `s = {word_doc(*WORDS[0])}`.' if j == 0 else
           f'The conjugate `σ{str(j).translate(SUP)} s = {word_doc(*WORDS[j])}` of the '
           'reducing unit.')
    w(wrap(f'/-- {doc} -/', 0))
    w(f'def s{j} : R11 := {tup(SJ[j])}')
w('''
/-- **The reduction identity**: an identity between integer polynomials in the 22 components of
`u` and `y`. The coefficients on the right are `D(d) = T (s · σ^d s) − T s`; all but the first
are negative. -/
theorem reduction_identity (u y : R11) :''')
w(wrap('    ' + ' + '.join(f'(T (u * s{j}) - T u) * T (s{j} * y)' for j in I) + ' =', 8, '+'))
w(wrap('      ' + ' + '.join(f'{lit(D[d])} * T (u * {shs("y", d)})' for d in I) + ' :=', 8, '+'))
w('''  red_generic (by decide +kernel) (by decide +kernel) u y

/-- **Reduced units are small**: if no conjugate of `s` lowers `T u`, then''')
w(f'`T u · T u⁻¹ ≤ {BOUND}`. -/')
w('theorem T_mul_T_le {u w : R11} (huw : u * w = 1)')
w(wrap('    ' + ' '.join(f'(h{j} : T u ≤ T (u * s{j}))' for j in I) + ' :', 4, ' '))
w(f'    T u * T w ≤ {BOUND} := by')
w('''  have key := reduction_identity u w
  have hT := T_mul_T u w
  have e1 : T (u * w) = 11 := by rw [huw, T_one]''')
w(wrap('  simp only [T_mul_eq] at key hT e1 ' + ' '.join(f'h{j}' for j in I), 4))
for j in I:
    w(f'  have a{j} : 0 ≤ (TM u s{j} - T u) * TM s{j} w :=')
    w(f'    mul_nonneg (sub_nonneg.2 h{j}) (T_nonneg _)')
for d in range(1, N):
    w(f'  have b{d} : 0 ≤ TM u {par(shs("w", d), d)} := T_nonneg _')
w('''  linarith

/-! ### 3. Finitely many classes, hence torsion -/

/-- **A unit has `T ≥ 11`**: the inequality of the means, with norm `±1`. -/
theorem eleven_le_T (w : R11ˣ) : 11 ≤ T (w : R11) := by
  have h := amgm (w : R11)
  have hN : Nm (w : R11) ^ 2 = 1 := by
    rcases (isUnit_iff_Nm _).mp w.isUnit with hn | hn <;> rw [hn] <;> norm_num
  rw [hN, mul_one] at h
  by_contra hlt
  have h1 : T (w : R11) ≤ 10 := by omega
  have h2 : T (w : R11) ^ 11 ≤ 10 ^ 11 := pow_le_pow_left₀ (T_nonneg _) h1 11
  have h3 : (10 : ℤ) ^ 11 < 11 ^ 11 := by norm_num
  linarith

/-- The square of every component is at most the trace form. -/
theorem sq_le_T (x : R11) :''')
w(wrap('    ' + ' ∧ '.join(f'x.x{i} ^ 2 ≤ T x' for i in I) + ' := by', 6, '∧'))
w('  have h := T_eq_sumSq x')
pairs = [f'(x.x{i} - x.x{j}) ^ 2' for i in I for j in I if i < j]
w(wrap('  have hD : 0 ≤ ' + ' + '.join(pairs) + ' := by', 6, '+'))
w('    positivity')
for i in I:
    w(f'  have h{i} := sq_nonneg x.x{i}')
w(f'  refine ⟨{", ".join(["?_"] * N)}⟩ <;> linarith')
xs = ", ".join(f"x.x{i}" for i in I)
w(f"""
/-- The eleven components of a number, as a function. -/
def comps (x : R11) : Fin 11 → ℤ :=
  ![{xs}]

/-- The number with given components. -/
def ofComps (v : Fin 11 → ℤ) : R11 := ⟨{", ".join(f"v {i}" for i in I)}⟩

theorem ofComps_comps (x : R11) : ofComps (comps x) = x := rfl

/-- **There are finitely many numbers with trace form below a bound.** -/
theorem finite_T_le (B : ℤ) : {{x : R11 | T x ≤ B}}.Finite := by
  have hfin : (ofComps '' Set.Icc (fun _ => -B) (fun _ => B)).Finite :=
    (Set.finite_Icc _ _).image _
  refine hfin.subset fun x hx => ?_
  have hx' : T x ≤ B := hx
  obtain ⟨{", ".join(f"h{i}" for i in I)}⟩ := sq_le_T x
  have b : ∀ a : ℤ, a ^ 2 ≤ T x → -B ≤ a ∧ a ≤ B := by
    intro a ha
    have e1 := Int.le_self_sq a
    have e2 := Int.le_self_sq (-a)
    rw [neg_sq] at e2
    constructor <;> linarith
  have hall : ∀ i : Fin 11, -B ≤ comps x i ∧ comps x i ≤ B := by
    intro i
    fin_cases i""")
w(wrap('    exacts [' + ', '.join(f'b _ h{i}' for i in I) + ']', 6))
w("""  exact (Set.mem_image _ _ _).mpr ⟨comps x,
    Set.mem_Icc.mpr ⟨fun i => (hall i).1, fun i => (hall i).2⟩, ofComps_comps x⟩
""")
w('''-- `maxRecDepth` in front of the eleven definitions: when Lean prepares the unfolding lemma of
-- a definition (for `rw [S0]`) it compares the two sides with the rule of multiplication
-- unfolded; for a product of ten units that is nested deeper than the default limit allows''')
for j in I:
    sg, e = WORDS[j]
    w('set_option maxRecDepth 8000 in')
    w(f'/-- The conjugate `σ{str(j).translate(SUP)} s` of the reducing unit, as a word in the '
      'ten units. -/' if j else '/-- The reducing unit, as a word in the ten units. -/')
    w(f'def S{j} : R11ˣ :=')
    w(wrap('  ' + ('1' if sg > 0 else '-1') + ' * (' +
           ' * '.join(f'H{k} ^ ({a} : ℤ)' for k, a in zip(KS, e)) + ')', 4, '*'))
w('')
for j in I:
    sg, e = WORDS[j]
    w(f'theorem S{j}_mem : S{j} ∈ C := by')
    w(f'  rw [S{j}]')
    w(f'  exact word_mem_C ({"Or.inl" if sg > 0 else "Or.inr"} rfl) ' + ' '.join(['_'] * 10))
    w('')
w('''/-- Brings the value of a word to a product of powers of the `η_k` and of their inverses. -/
macro "val_word" : tactic =>
  `(tactic| simp only [Units.val_mul, Units.val_neg, Units.val_one, zpow_neg, zpow_ofNat,
    zpow_zero, zpow_one, ← inv_pow, Units.val_pow_eq_pow_val, val_H2, val_H3, val_H4, val_H5,
    val_H6, val_H7, val_H8, val_H9, val_H10, val_H11, val_H2_inv, val_H3_inv, val_H4_inv,
    val_H5_inv, val_H6_inv, val_H7_inv, val_H8_inv, val_H9_inv, val_H10_inv, val_H11_inv])
''')
for j in I:
    w(f'theorem val_S{j} : (S{j} : R11) = s{j} := by')
    w(f'  rw [S{j}]')
    w('  val_word')
    w('  decide +kernel')
    w('')
w('''/-- **Every class modulo `C` contains a small number**: the least `T (u · c)`, `c ∈ C`, is not
lowered by any conjugate of the reducing unit. -/''')
w(f'theorem exists_small (u : R11ˣ) : ∃ c ∈ C, T ((u * c : R11ˣ) : R11) ≤ {SMALL} := by')
w('''  classical
  have hP : ∃ n : ℕ, ∃ c ∈ C, (T ((u * c : R11ˣ) : R11)).toNat = n := ⟨_, 1, C.one_mem, rfl⟩
  obtain ⟨c₀, hc₀, h0⟩ := Nat.find_spec hP
  have hmin : ∀ c ∈ C, T ((u * c₀ : R11ˣ) : R11) ≤ T ((u * c : R11ˣ) : R11) := by
    intro c hc
    have h1 : Nat.find hP ≤ (T ((u * c : R11ˣ) : R11)).toNat := Nat.find_min' hP ⟨c, hc, rfl⟩
    have h2 := T_nonneg ((u * c₀ : R11ˣ) : R11)
    have h3 := T_nonneg ((u * c : R11ˣ) : R11)
    omega
  refine ⟨c₀, hc₀, ?_⟩
  have key : ∀ t ∈ C, T ((u * c₀ : R11ˣ) : R11) ≤ T (((u * c₀ : R11ˣ) : R11) * (t : R11)) := by
    intro t ht
    have h1 := hmin (c₀ * t) (C.mul_mem hc₀ ht)
    rwa [← mul_assoc, Units.val_mul (u * c₀) t] at h1
  have hinv : ((u * c₀ : R11ˣ) : R11) * (((u * c₀)⁻¹ : R11ˣ) : R11) = 1 := Units.mul_inv _''')
w('  have h1 := T_mul_T_le hinv')
for j in I:
    w(f'    (by rw [← val_S{j}]; exact key _ S{j}_mem)')
w('''  have h2 := eleven_le_T (u * c₀)⁻¹
  have h3 := T_nonneg ((u * c₀ : R11ˣ) : R11)
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  omega

/-- **Every unit has a positive power in `C`.** -/
theorem htors : ∀ u : R11ˣ, ∃ m : ℕ, 0 < m ∧ u ^ m ∈ C :=''')
w(f'  Fermat.Kummer.Saturation.exists_pow_mem_of_finite C {{x : R11 | T x ≤ {SMALL}}}')
w('''    (finite_T_le _) exists_small

/-! ### 4. Characters modulo 47

The homomorphisms to a commutative ring `A` that send `t₁` to `r`: the sequence `τ_0 = 2`,
`τ_1 = r`, `τ_(k+1) = r·τ_k − τ_(k−1)` satisfies `τ_a·τ_b = τ_(a+b) + τ_(a−b)` (`tauSeq_mul`),
which is the rule for the products `t_a·t_b`; if moreover `τ_12 = τ_11` it has `τ_(23−k) = τ_k`
(`tauSeq_fold`), and if `1 + τ_1 + … + τ_11 = 0` then `t_k ↦ τ_k` respects the rule for the
number one. So `phi` below respects sums, products and one. (The lemmas about `tauSeq` are
those of `Fermat/Nineteen/Nine/Units.lean`, proved again here: that file carries the search
for 19.) -/

/-- The sequence `τ_0 = 2`, `τ_1 = r`, `τ_(k+2) = r·τ_(k+1) − τ_k` in a commutative ring. -/
def tauSeq {A : Type*} [CommRing A] (r : A) : ℕ → A
  | 0 => 2
  | 1 => r
  | n + 2 => r * tauSeq r (n + 1) - tauSeq r n

theorem tauSeq_zero {A : Type*} [CommRing A] (r : A) : tauSeq r 0 = 2 := rfl

theorem tauSeq_one {A : Type*} [CommRing A] (r : A) : tauSeq r 1 = r := rfl

theorem tauSeq_add_two {A : Type*} [CommRing A] (r : A) (n : ℕ) :
    tauSeq r (n + 2) = r * tauSeq r (n + 1) - tauSeq r n := rfl

/-- **The rule of the products**: `τ_a · τ_b = τ_(a+b) + τ_(a−b)`, written with `a = d + b`. -/
theorem tauSeq_mul {A : Type*} [CommRing A] (r : A) :
    ∀ b d : ℕ, tauSeq r (d + b) * tauSeq r b = tauSeq r (d + b + b) + tauSeq r d
  | 0, d => by
    change tauSeq r d * 2 = tauSeq r d + tauSeq r d
    ring
  | 1, d => by
    have e : tauSeq r (d + 1 + 1) = r * tauSeq r (d + 1) - tauSeq r d := rfl
    rw [e, tauSeq_one]
    ring
  | b + 2, d => by
    have h1 : tauSeq r (d + (b + 2)) * tauSeq r (b + 1) =
        tauSeq r (d + (b + 2) + (b + 1)) + tauSeq r (d + 1) := by
      have h := tauSeq_mul r (b + 1) (d + 1)
      rw [show d + 1 + (b + 1) = d + (b + 2) by omega] at h
      exact h
    have h0 : tauSeq r (d + (b + 2)) * tauSeq r b =
        tauSeq r (d + (b + 2) + b) + tauSeq r (d + 2) := by
      have h := tauSeq_mul r b (d + 2)
      rw [show d + 2 + b = d + (b + 2) by omega] at h
      exact h
    have e1 : tauSeq r (b + 2) = r * tauSeq r (b + 1) - tauSeq r b := rfl
    have e2 : tauSeq r (d + (b + 2) + (b + 2)) =
        r * tauSeq r (d + (b + 2) + (b + 1)) - tauSeq r (d + (b + 2) + b) := rfl
    have e3 : tauSeq r (d + 2) = r * tauSeq r (d + 1) - tauSeq r d := rfl
    linear_combination tauSeq r (d + (b + 2)) * e1 + r * h1 - h0 - e2 - e3

/-- If the sequence turns round between the eleventh and the twelfth term, it runs backwards
from there: `τ_(23−k) = τ_k`. -/
theorem tauSeq_fold {A : Type*} [CommRing A] (r : A) (f12 : tauSeq r 12 = tauSeq r 11) :''')
w(wrap('    ' + ' ∧ '.join(f'tauSeq r {k} = tauSeq r {23 - k}' for k in range(13, 23)) + ' := by',
       6, '∧'))
for k in range(3, 23):
    w(f'  have r{k} : tauSeq r {k} = r * tauSeq r {k - 1} - tauSeq r {k - 2} := rfl')
w('  have f13 : tauSeq r 13 = tauSeq r 10 := by linear_combination r13 - r12 + r * f12 + f12')
for k in range(14, 23):
    w(f'  have f{k} : tauSeq r {k} = tauSeq r {23 - k} := by')
    w(f'    linear_combination r{k} - r{25 - k} + r * f{k - 1} - f{k - 2}')
w(f'  exact ⟨{", ".join(f"f{k}" for k in range(13, 23))}⟩')
w('''
/-- The map `t_k ↦ τ k` on the eleven components, which belong to
`t₁, t₅, t₂, t₁₀, t₄, t₃, t₈, t₆, t₇, t₁₁, t₉` in this order. -/
def phi {A : Type*} [CommRing A] (τ : ℕ → A) (x : R11) : A :=''')
w(wrap('  ' + ' + '.join(f'x.x{i} * τ {E[i]}' for i in I), 4, '+'))
sum_tau = '1 + ' + ' + '.join(f'τ {k}' for k in range(1, 12)) + ' = 0'
w('''
theorem phi_zero {A : Type*} [CommRing A] (τ : ℕ → A) : phi τ 0 = 0 := by''')
w(wrap('  simp only [phi, ' + ', '.join(f'zero_x{i}' for i in I) +
       ', Int.cast_zero, zero_mul, add_zero]', 4))
w('''
theorem phi_add {A : Type*} [CommRing A] (τ : ℕ → A) (x y : R11) :
    phi τ (x + y) = phi τ x + phi τ y := by''')
w(wrap('  simp only [phi, ' + ', '.join(f'add_x{i}' for i in I) + ']', 4))
w('''  push_cast
  ring

/-- `phi` sends one to one, because one is `−t₁ − … − t₁₁`. -/
theorem phi_one {A : Type*} [CommRing A] (τ : ℕ → A)''')
w(wrap(f'    (hsum : {sum_tau}) : phi τ 1 = 1 := by', 6, '+'))
w(wrap('  simp only [phi, ' + ', '.join(f'one_x{i}' for i in I) + ']', 4))
w('''  push_cast
  linear_combination -hsum

/-- **`phi` respects products.** The difference `phi (x * y) − phi x * phi y` is a combination,
with the products of a component of `x` and a component of `y` as coefficients, of the 66
relations `τ_a·τ_b = τ_(a+b) + τ_(b−a)` (`1 ≤ a ≤ b ≤ 11`), of the relations `τ_k = τ_(23−k)`,
of `τ_0 = 2` and of `1 + τ_1 + … + τ_11 = 0`. -/
theorem phi_mul {A : Type*} [CommRing A] (τ : ℕ → A) (h0 : τ 0 = 2)
    (hmul : ∀ b d : ℕ, τ (d + b) * τ b = τ (d + b + b) + τ d)''')
w(wrap('    ' + ' '.join(f'(f{k} : τ {k} = τ {23 - k})' for k in range(12, 23)), 4, ' '))
w(wrap(f'    (hsum : {sum_tau}) (x y : R11) :', 6, '+'))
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
      ' - '.join(f'({" + ".join(f_coeff[k])}) * f{k}' for k in range(12, 23)) +
      f' - 2 * {sq} * hsum - {sq} * h0')
w(wrap('  linear_combination ' + lc, 4))
w('''
/-- **The ring homomorphism that sends `t₁` to `r`**, for `r` with `τ_12 = τ_11` and
`1 + τ_1 + … + τ_11 = 0`. -/
def phiHom {A : Type*} [CommRing A] (r : A) (f12 : tauSeq r 12 = tauSeq r 11)''')
sum_seq = '1 + ' + ' + '.join(f'tauSeq r {k}' for k in range(1, 12)) + ' = 0'
w(wrap(f'    (hsum : {sum_seq}) : R11 →+* A where', 6, '+'))
w('''  toFun := phi (tauSeq r)
  map_one' := phi_one _ hsum
  map_mul' := by''')
fs = ' '.join(f'f{k}' for k in range(13, 23))
w(f'    obtain ⟨{", ".join(f"f{k}" for k in range(13, 23))}⟩ := tauSeq_fold r f12')
w(wrap(f'    exact phi_mul _ (tauSeq_zero r) (tauSeq_mul r) f12 {fs} hsum', 6))
w('''  map_zero' := phi_zero _
  map_add' := phi_add _

local instance fact_prime_47 : Fact (Nat.Prime 47) := ⟨by norm_num⟩

/-- The images of `t₁` under ten of the eleven homomorphisms to the whole numbers modulo 47:
`4^j + 4^(−j)` for `j = 1, …, 10` (the order of `experiments/path_y_saturation.py`; `4` has
order 23 modulo 47). -/''')
w(f'def rs : Fin 10 → ZMod 47 := ![{", ".join(str(r) for r in RS)}]')
w('''
theorem rs_fold : ∀ j, tauSeq (rs j) 12 = tauSeq (rs j) 11 := by decide +kernel
''')
sum_rs = '1 + ' + ' + '.join(f'tauSeq (rs j) {k}' for k in range(1, 12)) + ' = 0'
w(wrap(f'theorem rs_sum : ∀ j, {sum_rs} := by', 4, '+'))
w('''  decide +kernel

/-- The ten ring homomorphisms to the whole numbers modulo 47. -/
def φ (j : Fin 10) : R11 →+* ZMod 47 := phiHom (rs j) (rs_fold j) (rs_sum j)

/-- The ten characters: the homomorphisms on the units. -/
def ψ (j : Fin 10) : R11ˣ →* (ZMod 47)ˣ := Units.map (φ j : R11 →* ZMod 47)

theorem val_ψ (j : Fin 10) (u : R11ˣ) :
    ((ψ j u : (ZMod 47)ˣ) : ZMod 47) = phi (tauSeq (rs j)) (u : R11) := rfl

/-- `4` modulo 47, of order 23. -/
def z47 : (ZMod 47)ˣ := ⟨4, 12, by decide, by decide⟩

theorem z47_ne_one : z47 ≠ 1 := by decide

theorem z47_pow : z47 ^ 23 = 1 := by decide +kernel

/-- The ten units as 11-tuples. -/''')
w(f'def ηs : Fin 10 → R11 := ![{", ".join(f"η{k}" for k in KS)}]')
w('''
theorem val_gens : ∀ k, ((gens k : R11ˣ) : R11) = ηs k := by decide

/-- The table of exponents: `(ψ j η_k)² = 4 ^ Amat j k`. Rows: the characters; columns:
`η₂, …, η₁₁`. -/
def Amat : Fin 10 → Fin 10 → ℕ :=''')
w('  ![' + ',\n    '.join('![' + ', '.join(str(a) for a in row) + ']' for row in A) + ']')
w('''
/-- The inverse of `Amat` modulo 23. -/
def Bmat : Fin 10 → Fin 10 → ℤ :=''')
w('  ![' + ',\n    '.join('![' + ', '.join(str(a) for a in row) + ']' for row in B) + ']')
w('''
/-- The table, checked: 100 equalities modulo 47. -/
theorem hA_val : ∀ j k, phi (tauSeq (rs j)) (ηs k) ^ 2 = (4 : ZMod 47) ^ Amat j k := by
  decide +kernel

theorem hA : ∀ j k, ψ j (gens k) ^ 2 = z47 ^ ((Amat j k : ℕ) : ℤ) := by
  intro j k
  apply Units.ext
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, val_ψ, val_gens]
  exact hA_val j k

theorem hBA : ∀ i k, ((23 : ℕ) : ℤ) ∣
    (∑ j, Bmat i j * ((Amat j k : ℕ) : ℤ)) - (if i = k then 1 else 0) := by
  decide +kernel

theorem ψ_neg_one (j : Fin 10) : ψ j (-1) ^ 2 = 1 := by
  rw [← map_pow, neg_one_sq, map_one]

/-- **`C` is saturated at 23**: an element of `C` that is the 23rd power of a unit is the 23rd
power of an element of `C`. -/
theorem hsat : ∀ c ∈ C, (∃ w : R11ˣ, c = w ^ 23) → ∃ v ∈ C, c = v ^ 23 :=
  Fermat.Kummer.Saturation.saturated_of_characters (p := 23) (by norm_num) (by decide) gens
    (fun _ : Fin 10 => 47) ψ (fun _ => z47) (fun _ => z47_ne_one) (fun _ => z47_pow)
    (fun _ => 2) (fun _ => rfl) (fun j k => ((Amat j k : ℕ) : ℤ)) hA Bmat hBA (-1) (by simp)
    ψ_neg_one

/-! ### 5. No 23rd root of one except one -/

/-- `μ` has no inverse: its norm is 23. -/
theorem not_isUnit_μ : ¬ IsUnit μ := by
  rw [isUnit_iff_Nm, Nm_μ]
  omega

/-- **Fermat's little theorem for 23**, in the form `23 ∣ k²³ − k`, by the twenty-three cases. -/
theorem twentyThree_dvd_pow_sub (k : ℤ) : (23 : ℤ) ∣ k ^ 23 - k := by
  have h0 : (23 : ℤ) ∣ k - k % 23 := ⟨k / 23, by omega⟩
  have h1 : (23 : ℤ) ∣ k ^ 23 - (k % 23) ^ 23 := h0.trans (sub_dvd_pow_sub_pow k (k % 23) 23)''')
w(wrap('  have h2 : ' + ' ∨ '.join(f'k % 23 = {i}' for i in range(P)) + ' := by', 6, '∨'))
w('''    omega
  have h3 : (23 : ℤ) ∣ (k % 23) ^ 23 - k % 23 := by''')
w(wrap('    rcases h2 with ' + ' | '.join(['h'] * P) + ' <;>', 6, '|'))
w('''      rw [h] <;> decide +kernel
  have h4 := dvd_sub (dvd_add h1 h3) h0
  have e : k ^ 23 - (k % 23) ^ 23 + ((k % 23) ^ 23 - k % 23) - (k - k % 23) = k ^ 23 - k := by
    ring
  rwa [e] at h4

/-- A unit whose 23rd power is `1` is congruent to `1` modulo `μ`. -/
theorem μ_dvd_sub_one_of_pow {x : R11} (hx : x ^ 23 = 1) : μ ∣ x - 1 := by
  have hc := μ_dvd_sub x
  generalize 2 * sumc x = k at hc
  have h1 : μ ∣ x ^ 23 - (k : R11) ^ 23 := hc.trans (sub_dvd_pow_sub_pow _ _ 23)
  rw [hx] at h1
  have h2 : (23 : ℤ) ∣ 1 - k ^ 23 := by
    rw [← μ_dvd_intCast]
    simpa only [Int.cast_sub, Int.cast_one, Int.cast_pow] using h1
  have h3 : (23 : ℤ) ∣ k - 1 := by
    have h4 := dvd_add h2 (twentyThree_dvd_pow_sub k)
    have e : 1 - k ^ 23 + (k ^ 23 - k) = -(k - 1) := by ring
    rw [e] at h4
    exact (dvd_neg).mp h4
  have h5 : μ ∣ ((k - 1 : ℤ) : R11) := (μ_dvd_intCast _).mpr h3
  have h6 := dvd_add hc h5
  have e : x - (k : R11) + ((k - 1 : ℤ) : R11) = x - 1 := by push_cast; ring
  rwa [e] at h6

/-- **`1` is the only unit whose 23rd power is `1`.** -/
theorem hroot : ∀ x : R11ˣ, x ^ 23 = 1 → x = 1 := by
  intro x hx
  have hx' : (x : R11) ^ 23 = 1 := by rw [← Units.val_pow_eq_pow_val, hx, Units.val_one]
  refine Fermat.Kummer.Saturation.units_eq_one_of_pow_prime_eq_one (p := 23) (n := 11)
    (by norm_num) (by norm_num) (by norm_num) μ not_isUnit_μ ?_ ?_ x
    (μ_dvd_sub_one_of_pow hx') hx
  · refine ⟨⟨κi, κ, ?_, κ_mul_κi⟩, ?_⟩
    · rw [mul_comm]
      exact κ_mul_κi
    · rw [Nat.cast_ofNat]
      exact twentyThree_eq.symm
  · rw [Nat.cast_ofNat]
    decide

end Fermat.TwentyThree.Eleven

#print axioms Fermat.TwentyThree.Eleven.mem_C_iff
#print axioms Fermat.TwentyThree.Eleven.htors
#print axioms Fermat.TwentyThree.Eleven.hsat
#print axioms Fermat.TwentyThree.Eleven.hroot''')

text = "\n".join(o) + "\n"
bad = [(n + 1, len(l)) for n, l in enumerate(text.split("\n")) if len(l) > 100]
assert not bad, bad
out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    ROOT, "Fermat", "TwentyThree", "Eleven", "Units.lean")
with open(out, "w", encoding="utf8") as f:
    f.write(text)
print("written", out, len(text.split("\n")) - 1, "lines")
