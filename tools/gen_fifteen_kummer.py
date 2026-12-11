#!/usr/bin/env python3
"""Writes Fermat/ThirtyOne/Fifteen/Kummer.lean: the lemma on units for the exponent 31.

    python3 tools/gen_fifteen_kummer.py [output file]

Adapted from tools/gen_fourteen_kummer.py (the same file for fourteen components, exponent
29), with the same structure and names: the logarithm proves the lemma on the subgroup `C` of
the known units (`hlog`), and `Fermat/Kummer/Saturation.lean` carries it to all units. The
numbers (the polynomial of `Λ_add`, the vectors `V_a`, the inverse matrix) are recomputed and
checked here; they are those of experiments/path_x_log.py 31.

What changes against 29, besides the numbers: the cut has even degree 14, and the coefficients
of `Λ(x + y + xy) − Λ(x) − Λ(y)` are all negative (as at 23, degree 10; at 29, degree 13, they
are all positive), so the sum is written with one sign in front, as in
tools/gen_eleven_kummer.py. As at 29, `Λ` needs a higher `maxRecDepth` to be compiled, and the
statements with the 105 terms are elaborated in a section where every exponent is read as a
natural number at once (see the comment written there).
"""
import os
import sys
from math import lcm

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "experiments"))
from path_x_real import Real
from path_x_log import inv_mod_matrix

P = 31
N = 15         # components
D = N - 1      # degree of the cut
E = P - 1      # 30
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    ROOT, "Fermat", "ThirtyOne", "Fifteen", "Kummer.lean")

# --- the cut logarithm -------------------------------------------------------------------
M = lcm(*range(1, D + 1))
assert M == 360360 and M % P != 0
LC = [(-1) ** (k + 1) * M // k for k in range(1, D + 1)]
assert LC == [360360, -180180, 120120, -90090, 72072, -60060, 51480, -45045, 40040, -36036,
              32760, -30030, 27720, -25740]


def pmul(a, b):
    r = {}
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            r[(i + k, j + l)] = r.get((i + k, j + l), 0) + c * d
    return r


def padd(a, b, s=1):
    r = dict(a)
    for k, c in b.items():
        r[k] = r.get(k, 0) + s * c
    return {k: c for k, c in r.items() if c != 0}


def Lam(p):
    r, q = {}, {(0, 0): 1}
    for k in range(1, D + 1):
        q = pmul(q, p)
        r = padd(r, {m: LC[k - 1] * c for m, c in q.items()})
    return r


X, Y = {(1, 0): 1}, {(0, 1): 1}
diff = padd(padd(Lam(padd(padd(X, Y), pmul(X, Y))), Lam(X), -1), Lam(Y), -1)
terms = sorted(diff.items())
assert len(terms) == 105 and all(i + j >= N for (i, j), _ in terms)
assert all(c < 0 for _, c in terms)       # at 29 (a cut of odd degree) they are all positive
terms = [(i, j, -c) for (i, j), c in terms]


def pw(v, e):
    return '' if e == 0 else (f' * {v}' if e == 1 else f' * {v} ^ {e}')


def wrap(items, indent, first_prefix='', sep=' + ', last_suffix='', width=100):
    """Joins items with sep, breaking lines at separators; continuation lines get indent."""
    lines, cur = [], first_prefix
    for n, it in enumerate(items):
        piece = it + (sep.rstrip() if n < len(items) - 1 else last_suffix)
        cand = cur + ('' if cur.endswith('(') or cur == first_prefix or cur.strip() == ''
                      else ' ') + piece
        if len(cand) > width and cur.strip() != '' and cur != first_prefix:
            lines.append(cur)
            cur = indent + piece
        else:
            cur = cand
    lines.append(cur)
    return '\n'.join(lines)


t_xy = [f'{c}{pw("x", i)}{pw("y", j)}' for i, j, c in terms]
t_ab = [f'{c}{pw("μ", i + j - N)}{pw("a", i)}{pw("b", j)}' for i, j, c in terms]

def trail(k):
    """The operator that follows the term of degree k."""
    return '' if k == D else (' +' if LC[k] > 0 else ' -')


lam_def = [f'{abs(LC[k - 1])} * x' + ('' if k == 1 else f' ^ {k}') + trail(k)
           for k in range(1, D + 1)]
lam_dvd = [f'{abs(LC[k - 1])}' + ('' if k == 1 else (f' * {P}' if k == 2 else f' * {P} ^ {k - 1}'))
           + ' * t' + ('' if k == 1 else f' ^ {k}') + trail(k) for k in range(1, D + 1)]

# --- the vectors -------------------------------------------------------------------------
V = {2: [13, 2, 16, 1, 19, 25, 29, 18, 4, 20, 15, 3, 30, 8, 14],
     3: [6, 7, 7, 7, 20, 1, 7, 18, 24, 22, 2, 26, 3, 29, 7],
     4: [11, 20, 20, 21, 3, 28, 28, 26, 18, 2, 17, 19, 0, 27, 8],
     5: [9, 21, 25, 3, 16, 11, 11, 22, 8, 10, 11, 30, 15, 20, 5],
     6: [20, 20, 9, 23, 21, 20, 1, 16, 11, 26, 22, 10, 6, 28, 15],
     7: [17, 17, 4, 10, 23, 6, 20, 16, 7, 3, 2, 30, 26, 18, 18],
     8: [10, 28, 3, 3, 5, 13, 29, 14, 12, 0, 4, 23, 20, 11, 11],
     9: [13, 13, 14, 14, 27, 21, 8, 25, 11, 15, 24, 28, 29, 1, 5],
     10: [24, 24, 24, 11, 30, 24, 13, 7, 9, 29, 5, 28, 2, 24, 25],
     11: [26, 9, 25, 30, 24, 22, 0, 11, 29, 13, 8, 27, 10, 7, 7],
     12: [14, 18, 27, 27, 10, 4, 4, 15, 19, 9, 4, 12, 22, 29, 3],
     13: [21, 27, 27, 16, 12, 22, 27, 19, 9, 2, 28, 17, 13, 4, 4],
     14: [2, 18, 23, 4, 21, 24, 24, 5, 22, 6, 1, 7, 9, 0, 20],
     15: [11, 16, 28, 1, 23, 17, 18, 29, 15, 30, 12, 6, 2, 13, 27]}
# the inverse modulo 31 of the matrix of the first fourteen components (rows)
INV = [[8, 6, 17, 8, 29, 15, 2, 1, 4, 16, 17, 16, 29, 12],
       [24, 12, 18, 25, 6, 17, 18, 7, 19, 14, 3, 14, 10, 20],
       [22, 16, 24, 11, 22, 2, 16, 13, 21, 26, 4, 22, 18, 6],
       [3, 0, 30, 12, 20, 0, 24, 17, 6, 3, 10, 7, 4, 23],
       [11, 2, 3, 18, 1, 8, 9, 1, 4, 20, 16, 5, 21, 24],
       [28, 18, 18, 24, 9, 24, 7, 3, 12, 6, 20, 17, 22, 30],
       [14, 16, 20, 28, 26, 22, 19, 19, 28, 7, 4, 25, 28, 5],
       [15, 24, 5, 12, 12, 3, 27, 17, 26, 13, 6, 11, 3, 9],
       [21, 9, 3, 14, 13, 11, 13, 25, 7, 19, 22, 28, 7, 24],
       [27, 7, 11, 30, 19, 28, 30, 10, 15, 23, 20, 29, 22, 26],
       [0, 19, 27, 28, 25, 14, 0, 8, 1, 7, 28, 4, 24, 11],
       [15, 27, 25, 5, 29, 15, 6, 20, 18, 9, 13, 10, 9, 9],
       [17, 13, 6, 21, 13, 21, 12, 28, 19, 25, 11, 14, 7, 17],
       [2, 30, 14, 19, 15, 27, 16, 14, 25, 23, 23, 29, 15, 2]]
assert len(V) == D and len(INV) == D and all(len(r) == D for r in INV)
# the vectors, recomputed: V_a = Λ(η_a^30 − 1) modulo 31
R = Real(P)
assert R.EXP == [1, 3, 9, 4, 12, 5, 15, 14, 11, 2, 6, 13, 8, 7, 10]
for a in range(2, N + 1):
    z = R.sub(R.pow(R.eta(a), E), R.ONE)
    acc, pw_ = R.ZERO, R.ONE
    for c in LC:
        pw_ = R.mul(pw_, z)
        acc = R.add(acc, R.scal(c, pw_))
    assert [c % P for c in acc] == V[a], a
A = list(range(2, N + 1))        # 2..15
# the inverse matrix, recomputed (the first invertible minor that path_x_log.py finds is this
# one, of the columns 0 to 13)
assert INV == inv_mod_matrix([V[a][:D] for a in A], P)
Q = {}
for a in A:
    for bi, b in enumerate(A):
        s = sum(V[a][c] * INV[c][bi] for c in range(D))
        d = 1 if a == b else 0
        assert (s - d) % P == 0
        Q[(a, b)] = (s - d) // P

sub = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')
o = []
w = o.append

sup = str.maketrans('0123456789', '⁰¹²³⁴⁵⁶⁷⁸⁹')
LAM_DOC = wrap([('' if k == 1 else ('− ' if LC[k - 1] < 0 else '+ ')) + f'{abs(LC[k - 1])}x' +
                ('' if k == 1 else str(k).translate(sup)) for k in range(1, D + 1)],
               '    ', '`Λ x = ', ' ', '`:')

w(f'''import Fermat.ThirtyOne.Fifteen.Units

/-!
# The lemma on units for the numbers with fifteen components

Generated by `tools/gen_fifteen_kummer.py`; change the generator, not this file.

The numbers are the 15-tuples of integers of `Fermat/ThirtyOne/Fifteen/Basic.lean`. Everything
in this file is built from whole numbers only: `ℤ`, `ℕ`, the 15-tuples, the group of 15-tuples
that have an inverse, and (through `Units.lean`) the whole numbers modulo 311. No real numbers,
no number fields, no polynomials.

It is the companion, for the exponent 31, of `Fermat/TwentyNine/Fourteen/Kummer.lean` (fourteen
components, exponent 29) and of `Fermat/TwentyThree/Eleven/Kummer.lean` (eleven components,
exponent 23), and follows them step by step with the same names.

## What is proved

**`kummer` (the lemma on units): a unit that is congruent to a whole number modulo 31 is a
31st power.**

This is classical: it is Kummer's lemma for the regular prime 31, usually proved with `p`-adic
logarithms or with Bernoulli numbers, together with the fact that the index of the circular
units in all units is prime to 31.

**As at 23 and 29, and unlike at 13, 17 and 19, the proof does not use a list of all units, and
none is proved here**: whether the subgroup `C` of the signed products of powers of
`η₂, …, η₁₅` (`Units.lean`) is the whole group of units is left open. The logarithm below
proves the lemma for the elements of `C` (`hlog`); `Units.lean` proves that every unit has a
power in `C` (`htors`), that `C` is saturated at 31 (`hsat`) and that `1` is the only 31st root
of `1` (`hroot`); and `Fermat.Kummer.Saturation.kummer_of_saturated` puts the four together:
for a unit `u ≡ k` with `u^m ∈ C`, `m = 31^a·m'`, the power `u^m'` is still congruent to a
whole number, its `31^a`-th power is in `C`, so by saturation and the absence of roots of one
it is in `C` itself, hence a 31st power by `hlog`; and `m'` is prime to 31.

## How

**The number `μ`.** `μ = 2 − t₁` has norm 31, and `μ¹⁵ = 31·κ` for a 15-tuple `κ`
(`μ_pow_fifteen`, in `Basic.lean`): modulo 31, a multiple of `μ¹⁵` is zero. Every number is
congruent to a whole number modulo `μ` (`μ_dvd_sub`, in `Basic.lean`: each `t_k − 2` is a
multiple of `μ`), and for a unit that whole number is prime to 31, so its 30th power is `1`
modulo 31 (Fermat's little theorem, `pow_thirty_sub_one`): **`w³⁰ ≡ 1` modulo `μ` for every
unit `w`** (`μ_dvd_pow_thirty_sub_one`).

**The cut logarithm.**
{LAM_DOC}
360360 times the series of `log (1 + x)`, cut after the fourteenth term (360360 is the least
common multiple of `1, …, 14`; it is prime to 31). Every term of `Λ(x + y + xy) − Λ(x) − Λ(y)`
has total degree at least 15 (`Λ_add`, an identity that holds in any commutative ring). So if
`μ` divides `x` and `y`, the difference is a multiple of `μ¹⁵`, hence of 31 (`Λ_add_dvd`). With
`ℓ w = Λ(w − 1)` this says: **on the numbers congruent to `1` modulo `μ`, `ℓ` turns products
into sums, modulo 31** (`ℓ_mul`, and `LogIs.mul`, `LogIs.pow` for the bookkeeping). In
particular `ℓ(w³¹) ≡ 0`, and `ℓ(w) ≡ 0` when `w ≡ 1` modulo 31 (`Λ_dvd`).

**The fourteen vectors.** For the fourteen units `η₂, …, η₁₅` of `Units.lean`, `ℓ(η_a³⁰)` is
computed modulo 31 (`logIs_η2` … `logIs_η15`): the fourteen 15-tuples `V₂, …, V₁₅`. They are
independent modulo 31: whole numbers `r₂, …, r₁₅` between 0 and 30 with `Σ r_a·V_a ≡ 0` are all
zero (`rem_eq_zero`).

**The lemma on `C`** (`hlog`). An element of `C` is `u = ± z³¹ · η₂^r₂ ⋯ η₁₅^r₁₅` with
`0 ≤ r_a < 31` (`mem_C_iff`, `word_split`). Then `u³⁰ = (z³⁰)³¹ · Π (η_a³⁰)^r_a`, all factors
congruent to 1 modulo `μ`, so `ℓ(u³⁰) ≡ Σ r_a·V_a` modulo 31. On the other hand `u ≡ k` modulo 31
with `k` prime to 31, so `u³⁰ ≡ k³⁰ ≡ 1` modulo 31 and `ℓ(u³⁰) ≡ 0`. Hence every `r_a` is zero
and `u = ± z³¹ = (± z)³¹`.

**The odd degree.** The norm of fifteen components sees the sign (`Nm (−x) = −Nm x`), unlike
that of fourteen. The norm is used twice here (`μ_dvd_pow_thirty_sub_one`,
`not_thirtyOne_dvd_unit`), both times only through "a unit has norm `±1`", so nothing changes
against fourteen components. The sign of `u` disappears in `u³⁰`, and `(−1)³¹ = −1`. What does
change with the parity is the cut: it has even degree 14 here, and the coefficients of
`Λ(x + y + xy) − Λ(x) − Λ(y)` are all negative (as at 23, degree 10; at 29, degree 13, they are
all positive), so `Λ_add` is written with one sign in front of the sum.

The polynomial of `Λ_add`, the vectors `V_a` and the inverse modulo 31 of the matrix of their
first fourteen components are printed by `experiments/path_x_log.py 31` (computed outside Lean;
every use of them is checked here).
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors
''')
w('''namespace Fermat.ThirtyOne.Fifteen

/-! ### The number `μ` -/

/-- `μ` divides 31 (31 is `μ¹⁵` times a unit). -/
theorem μ_dvd_thirtyOne : μ ∣ (31 : R15) := by
  have h := (μ_dvd_intCast 31).mpr (dvd_refl 31)
  rwa [Int.cast_ofNat] at h

/-- **Fermat's little theorem for 31**, by the thirty cases. -/
theorem pow_thirty_sub_one {c : ℤ} (h : ¬ (31 : ℤ) ∣ c) : (31 : ℤ) ∣ c ^ 30 - 1 := by
  have h0 : (31 : ℤ) ∣ c - c % 31 := ⟨c / 31, by omega⟩
  have h1 : (31 : ℤ) ∣ c ^ 30 - (c % 31) ^ 30 := h0.trans (sub_dvd_pow_sub_pow c (c % 31) 30)''')
w(wrap([f'c % 31 = {i}' for i in range(1, P)], '      ', '  have h2 : ', ' ∨ ', ' := by'))
w('''    omega
  have h3 : (31 : ℤ) ∣ (c % 31) ^ 30 - 1 := by''')
w(wrap(['h'] * E, '      ', '    rcases h2 with ', ' | ', ' <;>'))
w('''      rw [h] <;> decide +kernel
  have h4 := dvd_add h1 h3
  rwa [sub_add_sub_cancel] at h4

/-- A whole number divisible by 31 is divisible by 31 as a 15-tuple. -/
theorem thirtyOne_dvd_intCast {n : ℤ} (h : (31 : ℤ) ∣ n) : (31 : R15) ∣ (n : R15) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨(q : R15), by push_cast; ring⟩

/-- **The 30th power of a unit is congruent to 1 modulo `μ`.** -/
theorem μ_dvd_pow_thirty_sub_one (w : R15ˣ) : μ ∣ (w : R15) ^ 30 - 1 := by
  have hc := μ_dvd_sub (w : R15)
  generalize 2 * sumc (w : R15) = c at hc
  have h31 : ¬ (31 : ℤ) ∣ c := by
    intro h
    have h1 : μ ∣ (c : R15) := (μ_dvd_intCast c).mpr h
    have h2 : μ ∣ (w : R15) := by
      have := dvd_add hc h1
      rwa [sub_add_cancel] at this
    have h3 := Nm_dvd h2
    rw [Nm_μ] at h3
    rcases (isUnit_iff_Nm _).mp w.isUnit with h4 | h4 <;> rw [h4] at h3 <;> omega
  have h5 : μ ∣ (c : R15) ^ 30 - 1 := by
    have := (μ_dvd_intCast _).mpr (pow_thirty_sub_one h31)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h6 : μ ∣ (w : R15) ^ 30 - (c : R15) ^ 30 := hc.trans (sub_dvd_pow_sub_pow _ _ 30)
  have h7 := dvd_add h6 h5
  rwa [sub_add_sub_cancel] at h7

/-! ### The cut logarithm -/

-- `maxRecDepth`: a sum of fourteen products is nested deeper than the default limit allows when
-- Lean compiles the definition (the ten terms at 23 stay below it)
set_option maxRecDepth 30000 in
/-- 360360 times the series of `log (1 + x)`, cut after the fourteenth term. -/
def Λ (x : R15) : R15 :=''')
w(wrap(lam_def, '    ', '  ', ' ', ''))
w('''
section

-- In this section every exponent is read as a natural number at once. Without this rule Lean
-- settles the type of each exponent by a default, one exponent in each round, and tries all
-- the others again in every round. For the 105 terms of `Λ_add` below (210 exponents; three
-- for each term in `Λ_add_dvd`) that takes more than the default limit of heartbeats (so it
-- did already for the 91 terms at 29; the 55 terms at 23 stay below the limit).
local macro_rules | `($x ^ $y) => `(HPow.hPow $x ($y : ℕ))

/-- **The cut logarithm is additive up to terms of degree fifteen**: every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 15. (An identity between polynomials in
`x` and `y` with whole coefficients; it holds in any commutative ring.) -/
theorem Λ_add (x y : R15) :
    Λ (x + y + x * y) - Λ x - Λ y =''')
w(wrap(t_xy, '        ', '      -(', ' + ', ') := by'))
w('''  simp only [Λ]
  ring

theorem Λ_zero : Λ 0 = 0 := by decide +kernel

/-- For multiples of `μ` the cut logarithm is additive modulo 31: every term of the difference
is a multiple of `μ¹⁵ = 31·κ`. -/
theorem Λ_add_dvd {x y : R15} (hx : μ ∣ x) (hy : μ ∣ y) :
    (31 : R15) ∣ Λ (x + y + x * y) - Λ x - Λ y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy''')
w(wrap(t_ab, '    ', '  refine ⟨κ * -(', ' + ', '), ?_⟩'))
w('  rw [Λ_add]')
w(wrap(t_ab, '    ', '  linear_combination (-(', ' + ', ')) *'))
w('''    μ_pow_fifteen

/-- The cut logarithm of a multiple of 31 is a multiple of 31. -/
theorem Λ_dvd {x : R15} (h : (31 : R15) ∣ x) : (31 : R15) ∣ Λ x := by
  obtain ⟨t, rfl⟩ := h''')
w(wrap(lam_dvd, '    ', '  refine ⟨', ' ', ', ?_⟩'))
w('''  simp only [Λ]
  ring

end

/-- The cut logarithm of `w`, for `w` congruent to 1 modulo `μ`. -/
def ℓ (w : R15) : R15 := Λ (w - 1)

/-- The numbers congruent to 1 modulo `μ` are closed under products. -/
theorem one_mod_mul {w w' : R15} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) : μ ∣ w * w' - 1 := by
  have e : w * w' - 1 = (w - 1) * w' + (w' - 1) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right h w') h'

/-- **On the numbers congruent to 1 modulo `μ`, the cut logarithm turns products into sums,
modulo 31.** -/
theorem ℓ_mul {w w' : R15} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) :
    (31 : R15) ∣ ℓ (w * w') - (ℓ w + ℓ w') := by
  have e : w * w' - 1 = (w - 1) + (w' - 1) + (w - 1) * (w' - 1) := by ring
  have h1 := Λ_add_dvd h h'
  rw [sub_sub] at h1
  simp only [ℓ]
  rw [e]
  exact h1

/-- `w` is congruent to 1 modulo `μ`, and its cut logarithm is congruent to `L` modulo 31. -/
def LogIs (w L : R15) : Prop := μ ∣ w - 1 ∧ (31 : R15) ∣ ℓ w - L

theorem LogIs.self {w : R15} (h : μ ∣ w - 1) : LogIs w (ℓ w) :=
  ⟨h, by rw [sub_self]; exact dvd_zero _⟩

theorem LogIs.mul {w w' L L' : R15} (h : LogIs w L) (h' : LogIs w' L') :
    LogIs (w * w') (L + L') := by
  obtain ⟨h1, t, ht⟩ := h
  obtain ⟨h1', t', ht'⟩ := h'
  obtain ⟨s, hs⟩ := ℓ_mul h1 h1'
  refine ⟨one_mod_mul h1 h1', t + t' + s, ?_⟩
  generalize ℓ (w * w') = A at hs ⊢
  linear_combination ht + ht' + hs

theorem LogIs.mul_of_zero_left {w w' L' : R15} (h : LogIs w 0) (h' : LogIs w' L') :
    LogIs (w * w') L' := by
  have h1 := h.mul h'
  rwa [zero_add] at h1

theorem LogIs.one (L : R15) : LogIs 1 ((0 : ℤ) * L) := by
  refine ⟨by rw [sub_self]; exact dvd_zero _, ?_⟩
  have e : ℓ 1 - ((0 : ℤ) : R15) * L = 0 := by
    simp only [ℓ, sub_self, Λ_zero, Int.cast_zero, zero_mul]
  rw [e]
  exact dvd_zero _

theorem LogIs.pow {w L : R15} (h : LogIs w L) (n : ℕ) : LogIs (w ^ n) ((n : ℤ) * L) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LogIs.one L
  | succ n ih =>
    have h1 := ih.mul h
    have e : (((n + 1 : ℕ) : ℤ) : R15) * L = ((n : ℤ) : R15) * L + L := by push_cast; ring
    rw [pow_succ, e]
    exact h1

/-- The cut logarithm of a 31st power is zero modulo 31. -/
theorem logIs_pow_thirtyOne {w : R15} (h : μ ∣ w - 1) : LogIs (w ^ 31) 0 := by
  obtain ⟨h1, t, ht⟩ := (LogIs.self h).pow 31
  refine ⟨h1, t + ℓ w, ?_⟩
  push_cast at ht
  generalize ℓ (w ^ 31) = A at ht ⊢
  linear_combination ht

/-! ### The fourteen vectors -/
''')
for a in A:
    w(f'/-- The cut logarithm of `η{str(a).translate(sub)}³⁰` modulo 31. -/')
    w(f'def V{a} : R15 := ⟨{", ".join(map(str, V[a]))}⟩')
w('\nset_option Elab.async false\n')
for a in A:
    w(f'theorem logIs_η{a} : LogIs (η{a} ^ 30) V{a} :=')
    w(f'  ⟨μ_dvd_pow_thirty_sub_one H{a}, (thirtyOne_dvd_iff _).mpr (by decide +kernel)⟩\n')

w('''/-- **The fourteen vectors are independent modulo 31**: the matrix of their first fourteen
components is invertible modulo 31, so a combination with coefficients between 0 and 30 that
vanishes modulo 31 has all its coefficients zero. -/''')
w(wrap([f'{{{" ".join(f"r{a}" for a in A)} : ℕ}}'] + [f'(h{a} : r{a} < 31)' for a in A],
       '    ', 'theorem rem_eq_zero ', ' ', ''))
w(wrap([f'(r{a} : ℤ) * V{a}' for a in A], '      ', '    (h : (31 : R15) ∣ ', ' + ', ') :'))
w(wrap([f'r{a} = 0' for a in A], '      ', '    ', ' ∧ ', ' := by'))
w(wrap([f'⟨k{c}, c{c}⟩' for c in range(D)] + ['-⟩ :='], '      ', '  obtain ⟨', ', ', '',
       ).replace(', -⟩ :=', ', -⟩ :=').replace('⟩,\n      -⟩ :=', '⟩, -⟩ :='))
w('    (thirtyOne_dvd_iff _).mp h')
simps = ([f'add_x{c}' for c in range(D)] + [f'intCast_mul_x{c}' for c in range(D)] +
         [f'V{a}' for a in A])
w(wrap(simps, '    ', '  simp only [', ', ', '] at ' + ' '.join(f'c{c}' for c in range(D))))
w('  -- the columns of the inverse matrix modulo 31')
for bi, b in enumerate(A):
    w(f'  obtain ⟨m{b}, e{b}⟩ : ∃ m : ℤ, (r{b} : ℤ) = 31 * m :=')
    w(wrap([f'{INV[c][bi]} * k{c}' for c in range(D)], '      ', '    ⟨', ' + ', ' -'))
    w(wrap([f'{Q[(a, b)]} * r{a}' for a in A], '        ', '      (', ' + ', '), by'))
    w(wrap([f'{INV[c][bi]} * c{c}' for c in range(D)], '        ',
           '      linear_combination ', ' + ', '⟩'))
w('  clear h ' + ' '.join(f'c{c}' for c in range(D)))
w(f'  refine ⟨{", ".join(["?_"] * D)}⟩ <;> omega')

gs = ' '.join(f'g{a}' for a in A)
qs = ' '.join(f'q{a}' for a in A)
rs = ' '.join(f'r{a}' for a in A)
w('''
/-! ### The lemma on the known units -/

/-- Thirty-one does not divide a unit. -/
theorem not_thirtyOne_dvd_unit (w : R15ˣ) : ¬ (31 : R15) ∣ (w : R15) := by
  intro h
  have h1 : IsUnit (31 : R15) := isUnit_of_dvd_unit h w.isUnit
  have h2 := (isUnit_iff_Nm _).mp h1
  have h3 : Nm (31 : R15) = 23465261991844685929951 := by decide +kernel
  omega

/-- A unit that is congruent to the whole number `m` modulo 31: `m` is prime to 31. -/
theorem not_dvd_of_unit (w : R15ˣ) {m : ℤ} (h : (31 : R15) ∣ (w : R15) - m) : ¬ (31 : ℤ) ∣ m := by
  intro hm
  have h1 := dvd_add h (thirtyOne_dvd_intCast hm)
  rw [sub_add_cancel] at h1
  exact not_thirtyOne_dvd_unit w h1

theorem exists_quot_rem (a : ℤ) : ∃ (q : ℤ) (r : ℕ), r < 31 ∧ a = q * 31 + r :=
  ⟨a / 31, (a % 31).toNat, by omega, by omega⟩

/-- Splitting one exponent into a multiple of 31 and a remainder. -/
theorem word_split_base {G : Type*} [CommGroup G] (g : G) (q : ℤ) (r : ℕ) :
    g ^ (q * 31 + (r : ℤ)) = (g ^ q) ^ 31 * g ^ r := by
  rw [zpow_add, zpow_mul, zpow_natCast, zpow_ofNat]

/-- One more factor in a product that is already split. -/
theorem word_split_step {G : Type*} [CommGroup G] {X A B : G} (h : X = A ^ 31 * B) (g : G)
    (q : ℤ) (r : ℕ) : X * g ^ (q * 31 + (r : ℤ)) = (A * g ^ q) ^ 31 * (B * g ^ r) := by
  rw [h, word_split_base, mul_pow, mul_mul_mul_comm]

/-- Splitting the exponents of a word into multiples of 31 and remainders, in any commutative
group. (One factor after the other, with `word_split_step`: sorting all the factors at once by
the rules of commutativity, as the files for 23 and 29 do for ten and thirteen units, passes
the limit of heartbeats for fourteen.) -/''')
assert P ** N == 23465261991844685929951
w(f'theorem word_split {{G : Type*}} [CommGroup G] (ε {gs} : G)')
w(f'    ({qs} : ℤ)')
w(f'    ({rs} : ℕ) :')
w(wrap([f'g{a} ^ (q{a} * 31 + (r{a} : ℤ))' for a in A], '        ', '    ε * (', ' * ', ') ='))
w(wrap([f'g{a} ^ q{a}' for a in A], '          ', '      ε * (', ' * ', ') ^ 31 *'))
w(wrap([f'g{a} ^ r{a}' for a in A], '          ', '        (', ' * ', ') := by'))
w('  rw [mul_assoc ε]')
w('  congr 1')
w(f'  have h{A[0]} := word_split_base g{A[0]} q{A[0]} r{A[0]}')
for a in A[1:-1]:
    w(f'  have h{a} := word_split_step h{a - 1} g{a} q{a} r{a}')
w(f'  exact word_split_step h{A[-1] - 1} g{A[-1]} q{A[-1]} r{A[-1]}')
w("""

/-- **The lemma on the known units**: an element of `C` that is congruent to a whole number
modulo 31 is a 31st power. (At 19 this is the whole lemma, because there every unit is known to
be in the subgroup.) -/
theorem hlog : ∀ c ∈ C, (∃ k : ℤ, (31 : R15) ∣ (c : R15) - k) → ∃ v : R15ˣ, c = v ^ 31 := by
  rintro u hC ⟨k, hk⟩""")
w(f'  obtain ⟨ε, {", ".join(f"a{a}" for a in A)}, hε, hu⟩ :=')
w('    (mem_C_iff u).mp hC')
for a in A:
    w(f'  obtain ⟨q{a}, r{a}, hr{a}, rfl⟩ := exists_quot_rem a{a}')
w('  -- `u = ε · z³¹ · η₂^r₂ ⋯ η₁₅^r₁₅`')
w('  obtain ⟨z, hz⟩ : ∃ z : R15ˣ,')
w(wrap([f'H{a} ^ r{a}' for a in A], '        ', '      u = ε * z ^ 31 * (', ' * ', ') :='))
w(wrap([f'H{a} ^ q{a}' for a in A], '      ', '    ⟨', ' * ', ','))
w('      by rw [hu, word_split]⟩')
w('  have hval : (u : R15) = (ε : R15) * (z : R15) ^ 31 *')
w(wrap([f'η{a} ^ r{a}' for a in A], '        ', '      (', ' * ', ') := by'))
w('    rw [hz]')
w(wrap(['Units.val_mul', 'Units.val_pow_eq_pow_val'] + [f'val_H{a}' for a in A], '      ',
       '    simp only [', ', ', ']'))
w('  -- `u³⁰ = (z³⁰)³¹ · Π (η_a³⁰)^r_a` (the sign disappears)')
w('  have hpow : (u : R15) ^ 30 = ((z : R15) ^ 30) ^ 31 *')
w(wrap([f'(η{a} ^ 30) ^ r{a}' for a in A], '        ', '      (', ' * ', ') := by'))
w("""    rw [hval]
    rcases hε with rfl | rfl
    · rw [Units.val_one]
      ring
    · rw [Units.val_neg, Units.val_one]
      ring
  -- the cut logarithm of `u³⁰`, computed from the factors""")
w(wrap([f'(r{a} : ℤ) * V{a}' for a in A], '      ', '  have L : LogIs ((u : R15) ^ 30) (', ' + ',
       ') := by'))
w('    rw [hpow]')
w('    exact (logIs_pow_thirtyOne (μ_dvd_pow_thirty_sub_one z)).mul_of_zero_left')
parts = (['(' * D + 'logIs_η2.pow r2).mul'] +
         [f'(logIs_η{a}.pow r{a})).mul' for a in A[1:-1]] + [f'(logIs_η{A[-1]}.pow r{A[-1]}))'])
w(wrap(parts, '        ', '      ', ' ', ''))
w("""  -- and computed from `u ≡ k` modulo 31
  have hk31 : ¬ (31 : ℤ) ∣ k := not_dvd_of_unit u hk
  have h1 : (31 : R15) ∣ (u : R15) ^ 30 - (k : R15) ^ 30 := hk.trans (sub_dvd_pow_sub_pow _ _ 30)
  have h2 : (31 : R15) ∣ (k : R15) ^ 30 - 1 := by
    have := thirtyOne_dvd_intCast (pow_thirty_sub_one hk31)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h3 : (31 : R15) ∣ (u : R15) ^ 30 - 1 := by
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  have h4 : (31 : R15) ∣ ℓ ((u : R15) ^ 30) := Λ_dvd h3
  have h5 := (dvd_sub_right h4).mp L.2
  -- so the remainders vanish""")
w(f'  obtain ⟨{", ".join(["rfl"] * D)}⟩ :=')
w(f'    rem_eq_zero {" ".join(f"hr{a}" for a in A)} h5')
w("""  have hε31 : ε ^ 31 = ε := by
    rcases hε with rfl | rfl
    · rw [one_pow]
    · exact Odd.neg_one_pow (by decide)
  refine ⟨ε * z, ?_⟩
  rw [hz]
  simp only [pow_zero, mul_one]
  rw [mul_pow, hε31]

/-! ### The lemma on units -/

/-- **The lemma on units**: a unit that is congruent to a whole number modulo 31 is a
31st power. From the lemma on `C` (`hlog`) and the three facts of `Units.lean`: every unit has a
power in `C` (`htors`), `C` is saturated at 31 (`hsat`), and `1` is the only 31st root of `1`
(`hroot`). -/
theorem kummer (u : R15ˣ) (h : ∃ k : ℤ, (31 : R15) ∣ (u : R15) - k) : ∃ v : R15ˣ, u = v ^ 31 :=
  Fermat.Kummer.Saturation.kummer_of_saturated (p := 31) (by norm_num) C htors hsat hlog hroot
    u h

end Fermat.ThirtyOne.Fifteen

#print axioms Fermat.ThirtyOne.Fifteen.hlog
#print axioms Fermat.ThirtyOne.Fifteen.kummer""")

text = '\n'.join(o) + '\n'
bad = [(n + 1, len(l)) for n, l in enumerate(text.split('\n')) if len(l) > 100]
assert not bad, bad
with open(OUT, 'w', encoding='utf-8') as f:
    f.write(text)
print('written', OUT, len(text.split('\n')) - 1, 'lines')
