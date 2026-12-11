#!/usr/bin/env python3
"""Writes Fermat/TwentyNine/Fourteen/Kummer.lean: the lemma on units for the exponent 29.

    python3 tools/gen_fourteen_kummer.py [output file]

Adapted from tools/gen_eleven_kummer.py (the same file for eleven components, exponent 23),
with the same structure and names: the logarithm proves the lemma on the subgroup `C` of the
known units (`hlog`), and `Fermat/Kummer/Saturation.lean` carries it to all units. The numbers
(the polynomial of `Λ_add`, the vectors `V_a`, the inverse matrix) are recomputed and checked
here; they are those of experiments/path_x_log.py 29.

What changes against 23, besides the numbers: the cut has odd degree 13, and the coefficients
of `Λ(x + y + xy) − Λ(x) − Λ(y)` are all positive (at 23, degree 10, they are all negative);
`Λ` needs a higher `maxRecDepth` to be compiled; and the statements with the 91 terms are
elaborated in a section where every exponent is read as a natural number at once (see the
comment written there), because with the default rule they pass the limit of heartbeats.
"""
import os
import sys
from math import lcm

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "experiments"))
from path_x_real import Real
from path_x_log import inv_mod_matrix

P = 29
N = 14         # components
D = N - 1      # degree of the cut
E = P - 1      # 28
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    ROOT, "Fermat", "TwentyNine", "Fourteen", "Kummer.lean")

# --- the cut logarithm -------------------------------------------------------------------
M = lcm(*range(1, D + 1))
assert M == 360360 and M % P != 0
LC = [(-1) ** (k + 1) * M // k for k in range(1, D + 1)]
assert LC == [360360, -180180, 120120, -90090, 72072, -60060, 51480, -45045, 40040, -36036,
              32760, -30030, 27720]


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
assert len(terms) == 91 and all(i + j >= N for (i, j), _ in terms)
assert all(c > 0 for _, c in terms)       # at 23 (a cut of even degree) they are all negative
terms = [(i, j, c) for (i, j), c in terms]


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
V = {2: [17, 20, 10, 2, 27, 25, 22, 9, 16, 5, 3, 13, 28, 6],
     3: [9, 26, 23, 26, 18, 26, 28, 27, 12, 19, 26, 17, 7, 26],
     4: [23, 8, 1, 12, 0, 23, 18, 2, 25, 21, 8, 16, 12, 5],
     5: [10, 21, 15, 12, 7, 19, 13, 16, 15, 0, 22, 4, 5, 15],
     6: [14, 0, 7, 25, 24, 14, 19, 8, 14, 17, 22, 10, 16, 13],
     7: [28, 17, 0, 6, 11, 27, 4, 8, 21, 13, 17, 24, 6, 21],
     8: [22, 14, 18, 3, 10, 25, 16, 27, 18, 1, 24, 21, 15, 18],
     9: [28, 23, 11, 4, 15, 6, 25, 21, 9, 8, 23, 16, 5, 9],
     10: [3, 1, 2, 17, 10, 3, 12, 22, 3, 20, 3, 6, 3, 11],
     11: [26, 19, 4, 13, 2, 11, 28, 5, 8, 14, 11, 7, 15, 11],
     12: [1, 5, 10, 9, 23, 20, 7, 28, 24, 19, 20, 6, 9, 22],
     13: [6, 13, 24, 20, 1, 6, 18, 25, 14, 23, 4, 8, 20, 21],
     14: [9, 19, 27, 2, 4, 7, 20, 13, 24, 26, 16, 1, 23, 12]}
# the inverse modulo 29 of the matrix of the first thirteen components (rows)
INV = [[19, 27, 5, 4, 0, 5, 8, 20, 27, 24, 7, 2, 0],
       [16, 0, 24, 11, 27, 0, 13, 18, 2, 15, 7, 10, 5],
       [16, 8, 21, 11, 0, 20, 3, 22, 9, 13, 5, 15, 0],
       [21, 13, 21, 9, 8, 18, 0, 0, 9, 17, 7, 5, 20],
       [16, 3, 26, 11, 13, 22, 0, 0, 7, 24, 15, 2, 18],
       [7, 0, 21, 19, 3, 0, 5, 27, 9, 24, 20, 2, 22],
       [5, 0, 12, 24, 0, 0, 0, 0, 17, 22, 10, 7, 0],
       [9, 5, 10, 14, 0, 27, 20, 8, 22, 24, 7, 2, 0],
       [16, 0, 14, 11, 5, 0, 18, 13, 12, 3, 7, 22, 27],
       [16, 20, 21, 11, 0, 8, 22, 3, 9, 8, 12, 20, 0],
       [14, 18, 21, 16, 20, 13, 0, 0, 9, 27, 7, 24, 8],
       [16, 22, 19, 11, 18, 3, 0, 0, 14, 24, 27, 2, 13],
       [24, 0, 21, 2, 22, 0, 27, 5, 9, 24, 25, 2, 3]]
assert len(V) == D and len(INV) == D and all(len(r) == D for r in INV)
# the vectors, recomputed: V_a = Λ(η_a^28 − 1) modulo 29
R = Real(P)
assert R.EXP == [1, 2, 4, 8, 13, 3, 6, 12, 5, 10, 9, 11, 7, 14]
for a in range(2, N + 1):
    z = R.sub(R.pow(R.eta(a), E), R.ONE)
    acc, pw_ = R.ZERO, R.ONE
    for c in LC:
        pw_ = R.mul(pw_, z)
        acc = R.add(acc, R.scal(c, pw_))
    assert [c % P for c in acc] == V[a], a
A = list(range(2, N + 1))        # 2..14
# the inverse matrix, recomputed (the first invertible minor that path_x_log.py finds is this
# one, of the columns 0 to 12)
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

w(f'''import Fermat.TwentyNine.Fourteen.Units

/-!
# The lemma on units for the numbers with fourteen components

Generated by `tools/gen_fourteen_kummer.py`; change the generator, not this file.

The numbers are the 14-tuples of integers of `Fermat/TwentyNine/Fourteen/Basic.lean`. Everything
in this file is built from whole numbers only: `ℤ`, `ℕ`, the 14-tuples, the group of 14-tuples
that have an inverse, and (through `Units.lean`) the whole numbers modulo 59 and modulo 233. No
real numbers, no number fields, no polynomials.

It is the companion, for the exponent 29, of `Fermat/TwentyThree/Eleven/Kummer.lean` (eleven
components, exponent 23), and follows it step by step with the same names.

## What is proved

**`kummer` (the lemma on units): a unit that is congruent to a whole number modulo 29 is a
29th power.**

This is classical: it is Kummer's lemma for the regular prime 29, usually proved with `p`-adic
logarithms or with Bernoulli numbers, together with the fact that the index of the circular
units in all units is prime to 29.

**As at 23, and unlike at 13, 17 and 19, the proof does not use a list of all units, and none
is proved here**: whether the subgroup `C` of the signed products of powers of `η₂, …, η₁₄`
(`Units.lean`) is the whole group of units is left open. The logarithm below proves the lemma
for the elements of `C` (`hlog`); `Units.lean` proves that every unit has a power in `C`
(`htors`), that `C` is saturated at 29 (`hsat`) and that `1` is the only 29th root of `1`
(`hroot`); and `Fermat.Kummer.Saturation.kummer_of_saturated` puts the four together: for a
unit `u ≡ k` with `u^m ∈ C`, `m = 29^a·m'`, the power `u^m'` is still congruent to a whole
number, its `29^a`-th power is in `C`, so by saturation and the absence of roots of one it is
in `C` itself, hence a 29th power by `hlog`; and `m'` is prime to 29.

## How

**The number `μ`.** `μ = 2 − t₁` has norm 29, and `μ¹⁴ = 29·κ` for a 14-tuple `κ`
(`μ_pow_fourteen`, in `Basic.lean`): modulo 29, a multiple of `μ¹⁴` is zero. Every number is
congruent to a whole number modulo `μ` (`μ_dvd_sub`, in `Basic.lean`: each `t_k − 2` is a
multiple of `μ`), and for a unit that whole number is prime to 29, so its 28th power is `1`
modulo 29 (Fermat's little theorem, `pow_twentyEight_sub_one`): **`w²⁸ ≡ 1` modulo `μ` for every
unit `w`** (`μ_dvd_pow_twentyEight_sub_one`).

**The cut logarithm.**
{LAM_DOC}
360360 times the series of `log (1 + x)`, cut after the thirteenth term (360360 is the least
common multiple of `1, …, 13`; it is prime to 29). Every term of `Λ(x + y + xy) − Λ(x) − Λ(y)`
has total degree at least 14 (`Λ_add`, an identity that holds in any commutative ring). So if
`μ` divides `x` and `y`, the difference is a multiple of `μ¹⁴`, hence of 29 (`Λ_add_dvd`). With
`ℓ w = Λ(w − 1)` this says: **on the numbers congruent to `1` modulo `μ`, `ℓ` turns products
into sums, modulo 29** (`ℓ_mul`, and `LogIs.mul`, `LogIs.pow` for the bookkeeping). In
particular `ℓ(w²⁹) ≡ 0`, and `ℓ(w) ≡ 0` when `w ≡ 1` modulo 29 (`Λ_dvd`).

**The thirteen vectors.** For the thirteen units `η₂, …, η₁₄` of `Units.lean`, `ℓ(η_a²⁸)` is
computed modulo 29 (`logIs_η2` … `logIs_η14`): the thirteen 14-tuples `V₂, …, V₁₄`. They are
independent modulo 29: whole numbers `r₂, …, r₁₄` between 0 and 28 with `Σ r_a·V_a ≡ 0` are all
zero (`rem_eq_zero`).

**The lemma on `C`** (`hlog`). An element of `C` is `u = ± z²⁹ · η₂^r₂ ⋯ η₁₄^r₁₄` with
`0 ≤ r_a < 29` (`mem_C_iff`, `word_split`). Then `u²⁸ = (z²⁸)²⁹ · Π (η_a²⁸)^r_a`, all factors
congruent to 1 modulo `μ`, so `ℓ(u²⁸) ≡ Σ r_a·V_a` modulo 29. On the other hand `u ≡ k` modulo 29
with `k` prime to 29, so `u²⁸ ≡ k²⁸ ≡ 1` modulo 29 and `ℓ(u²⁸) ≡ 0`. Hence every `r_a` is zero
and `u = ± z²⁹ = (± z)²⁹`.

**The even degree.** The norm of fourteen components does not see the sign
(`Nm (−x) = Nm x`). The norm is used twice here (`μ_dvd_pow_twentyEight_sub_one`,
`not_twentyNine_dvd_unit`), both times only through "a unit has norm `±1`", so nothing changes
against eleven components. The sign of `u` disappears in `u²⁸`, and `(−1)²⁹ = −1`.

The polynomial of `Λ_add`, the vectors `V_a` and the inverse modulo 29 of the matrix of their
first thirteen components are printed by `experiments/path_x_log.py 29` (computed outside Lean;
every use of them is checked here).
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors
''')
w('''namespace Fermat.TwentyNine.Fourteen

/-! ### The number `μ` -/

/-- `μ` divides 29 (29 is `μ¹⁴` times a unit). -/
theorem μ_dvd_twentyNine : μ ∣ (29 : R14) := by
  have h := (μ_dvd_intCast 29).mpr (dvd_refl 29)
  rwa [Int.cast_ofNat] at h

/-- **Fermat's little theorem for 29**, by the twenty-eight cases. -/
theorem pow_twentyEight_sub_one {c : ℤ} (h : ¬ (29 : ℤ) ∣ c) : (29 : ℤ) ∣ c ^ 28 - 1 := by
  have h0 : (29 : ℤ) ∣ c - c % 29 := ⟨c / 29, by omega⟩
  have h1 : (29 : ℤ) ∣ c ^ 28 - (c % 29) ^ 28 := h0.trans (sub_dvd_pow_sub_pow c (c % 29) 28)''')
w(wrap([f'c % 29 = {i}' for i in range(1, P)], '      ', '  have h2 : ', ' ∨ ', ' := by'))
w('''    omega
  have h3 : (29 : ℤ) ∣ (c % 29) ^ 28 - 1 := by''')
w(wrap(['h'] * E, '      ', '    rcases h2 with ', ' | ', ' <;>'))
w('''      rw [h] <;> decide +kernel
  have h4 := dvd_add h1 h3
  rwa [sub_add_sub_cancel] at h4

/-- A whole number divisible by 29 is divisible by 29 as an 14-tuple. -/
theorem twentyNine_dvd_intCast {n : ℤ} (h : (29 : ℤ) ∣ n) : (29 : R14) ∣ (n : R14) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨(q : R14), by push_cast; ring⟩

/-- **The 28nd power of a unit is congruent to 1 modulo `μ`.** -/
theorem μ_dvd_pow_twentyEight_sub_one (w : R14ˣ) : μ ∣ (w : R14) ^ 28 - 1 := by
  have hc := μ_dvd_sub (w : R14)
  generalize 2 * sumc (w : R14) = c at hc
  have h29 : ¬ (29 : ℤ) ∣ c := by
    intro h
    have h1 : μ ∣ (c : R14) := (μ_dvd_intCast c).mpr h
    have h2 : μ ∣ (w : R14) := by
      have := dvd_add hc h1
      rwa [sub_add_cancel] at this
    have h3 := Nm_dvd h2
    rw [Nm_μ] at h3
    rcases (isUnit_iff_Nm _).mp w.isUnit with h4 | h4 <;> rw [h4] at h3 <;> omega
  have h5 : μ ∣ (c : R14) ^ 28 - 1 := by
    have := (μ_dvd_intCast _).mpr (pow_twentyEight_sub_one h29)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h6 : μ ∣ (w : R14) ^ 28 - (c : R14) ^ 28 := hc.trans (sub_dvd_pow_sub_pow _ _ 28)
  have h7 := dvd_add h6 h5
  rwa [sub_add_sub_cancel] at h7

/-! ### The cut logarithm -/

-- `maxRecDepth`: a sum of thirteen products is nested deeper than the default limit allows when
-- Lean compiles the definition (the ten terms at 23 stay below it)
set_option maxRecDepth 30000 in
/-- 360360 times the series of `log (1 + x)`, cut after the thirteenth term. -/
def Λ (x : R14) : R14 :=''')
w(wrap(lam_def, '    ', '  ', ' ', ''))
w('''
section

-- In this section every exponent is read as a natural number at once. Without this rule Lean
-- settles the type of each exponent by a default, one exponent in each round, and tries all
-- the others again in every round. For the 91 terms of `Λ_add` below (182 exponents; three
-- for each term in `Λ_add_dvd`) that takes about twenty seconds for each statement and more
-- than the default limit of heartbeats; the 55 terms at 23 stay below the limit.
local macro_rules | `($x ^ $y) => `(HPow.hPow $x ($y : ℕ))

/-- **The cut logarithm is additive up to terms of degree fourteen**: every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 14. (An identity between polynomials in
`x` and `y` with whole coefficients; it holds in any commutative ring.) -/
theorem Λ_add (x y : R14) :
    Λ (x + y + x * y) - Λ x - Λ y =''')
w(wrap(t_xy, '        ', '      ', ' + ', ' := by'))
w('''  simp only [Λ]
  ring

theorem Λ_zero : Λ 0 = 0 := by decide +kernel

/-- For multiples of `μ` the cut logarithm is additive modulo 29: every term of the difference
is a multiple of `μ¹⁴ = 29·κ`. -/
theorem Λ_add_dvd {x y : R14} (hx : μ ∣ x) (hy : μ ∣ y) :
    (29 : R14) ∣ Λ (x + y + x * y) - Λ x - Λ y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy''')
w(wrap(t_ab, '    ', '  refine ⟨κ * (', ' + ', '), ?_⟩'))
w('  rw [Λ_add]')
w(wrap(t_ab, '    ', '  linear_combination (', ' + ', ') *'))
w('''    μ_pow_fourteen

/-- The cut logarithm of a multiple of 29 is a multiple of 29. -/
theorem Λ_dvd {x : R14} (h : (29 : R14) ∣ x) : (29 : R14) ∣ Λ x := by
  obtain ⟨t, rfl⟩ := h''')
w(wrap(lam_dvd, '    ', '  refine ⟨', ' ', ', ?_⟩'))
w('''  simp only [Λ]
  ring

end

/-- The cut logarithm of `w`, for `w` congruent to 1 modulo `μ`. -/
def ℓ (w : R14) : R14 := Λ (w - 1)

/-- The numbers congruent to 1 modulo `μ` are closed under products. -/
theorem one_mod_mul {w w' : R14} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) : μ ∣ w * w' - 1 := by
  have e : w * w' - 1 = (w - 1) * w' + (w' - 1) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right h w') h'

/-- **On the numbers congruent to 1 modulo `μ`, the cut logarithm turns products into sums,
modulo 29.** -/
theorem ℓ_mul {w w' : R14} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) :
    (29 : R14) ∣ ℓ (w * w') - (ℓ w + ℓ w') := by
  have e : w * w' - 1 = (w - 1) + (w' - 1) + (w - 1) * (w' - 1) := by ring
  have h1 := Λ_add_dvd h h'
  rw [sub_sub] at h1
  simp only [ℓ]
  rw [e]
  exact h1

/-- `w` is congruent to 1 modulo `μ`, and its cut logarithm is congruent to `L` modulo 29. -/
def LogIs (w L : R14) : Prop := μ ∣ w - 1 ∧ (29 : R14) ∣ ℓ w - L

theorem LogIs.self {w : R14} (h : μ ∣ w - 1) : LogIs w (ℓ w) :=
  ⟨h, by rw [sub_self]; exact dvd_zero _⟩

theorem LogIs.mul {w w' L L' : R14} (h : LogIs w L) (h' : LogIs w' L') :
    LogIs (w * w') (L + L') := by
  obtain ⟨h1, t, ht⟩ := h
  obtain ⟨h1', t', ht'⟩ := h'
  obtain ⟨s, hs⟩ := ℓ_mul h1 h1'
  refine ⟨one_mod_mul h1 h1', t + t' + s, ?_⟩
  generalize ℓ (w * w') = A at hs ⊢
  linear_combination ht + ht' + hs

theorem LogIs.mul_of_zero_left {w w' L' : R14} (h : LogIs w 0) (h' : LogIs w' L') :
    LogIs (w * w') L' := by
  have h1 := h.mul h'
  rwa [zero_add] at h1

theorem LogIs.one (L : R14) : LogIs 1 ((0 : ℤ) * L) := by
  refine ⟨by rw [sub_self]; exact dvd_zero _, ?_⟩
  have e : ℓ 1 - ((0 : ℤ) : R14) * L = 0 := by
    simp only [ℓ, sub_self, Λ_zero, Int.cast_zero, zero_mul]
  rw [e]
  exact dvd_zero _

theorem LogIs.pow {w L : R14} (h : LogIs w L) (n : ℕ) : LogIs (w ^ n) ((n : ℤ) * L) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LogIs.one L
  | succ n ih =>
    have h1 := ih.mul h
    have e : (((n + 1 : ℕ) : ℤ) : R14) * L = ((n : ℤ) : R14) * L + L := by push_cast; ring
    rw [pow_succ, e]
    exact h1

/-- The cut logarithm of a 29rd power is zero modulo 29. -/
theorem logIs_pow_twentyNine {w : R14} (h : μ ∣ w - 1) : LogIs (w ^ 29) 0 := by
  obtain ⟨h1, t, ht⟩ := (LogIs.self h).pow 29
  refine ⟨h1, t + ℓ w, ?_⟩
  push_cast at ht
  generalize ℓ (w ^ 29) = A at ht ⊢
  linear_combination ht

/-! ### The thirteen vectors -/
''')
for a in A:
    w(f'/-- The cut logarithm of `η{str(a).translate(sub)}²⁸` modulo 29. -/')
    w(f'def V{a} : R14 := ⟨{", ".join(map(str, V[a]))}⟩')
w('\nset_option Elab.async false\n')
for a in A:
    w(f'theorem logIs_η{a} : LogIs (η{a} ^ 28) V{a} :=')
    w(f'  ⟨μ_dvd_pow_twentyEight_sub_one H{a}, (twentyNine_dvd_iff _).mpr (by decide +kernel)⟩\n')

w('''/-- **The thirteen vectors are independent modulo 29**: the matrix of their first thirteen
components is invertible modulo 29, so a combination with coefficients between 0 and 28 that
vanishes modulo 29 has all its coefficients zero. -/''')
w(wrap([f'{{{" ".join(f"r{a}" for a in A)} : ℕ}}'] + [f'(h{a} : r{a} < 29)' for a in A],
       '    ', 'theorem rem_eq_zero ', ' ', ''))
w(wrap([f'(r{a} : ℤ) * V{a}' for a in A], '      ', '    (h : (29 : R14) ∣ ', ' + ', ') :'))
w(wrap([f'r{a} = 0' for a in A], '      ', '    ', ' ∧ ', ' := by'))
w(wrap([f'⟨k{c}, c{c}⟩' for c in range(D)] + ['-⟩ :='], '      ', '  obtain ⟨', ', ', '',
       ).replace(', -⟩ :=', ', -⟩ :=').replace('⟩,\n      -⟩ :=', '⟩, -⟩ :='))
w('    (twentyNine_dvd_iff _).mp h')
simps = ([f'add_x{c}' for c in range(D)] + [f'intCast_mul_x{c}' for c in range(D)] +
         [f'V{a}' for a in A])
w(wrap(simps, '    ', '  simp only [', ', ', '] at ' + ' '.join(f'c{c}' for c in range(D))))
w('  -- the columns of the inverse matrix modulo 29')
for bi, b in enumerate(A):
    w(f'  obtain ⟨m{b}, e{b}⟩ : ∃ m : ℤ, (r{b} : ℤ) = 29 * m :=')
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

/-- Twenty-nine does not divide a unit. -/
theorem not_twentyNine_dvd_unit (w : R14ˣ) : ¬ (29 : R14) ∣ (w : R14) := by
  intro h
  have h1 : IsUnit (29 : R14) := isUnit_of_dvd_unit h w.isUnit
  have h2 := (isUnit_iff_Nm _).mp h1
  have h3 : Nm (29 : R14) = 297558232675799463481 := by decide +kernel
  omega

/-- A unit that is congruent to the whole number `m` modulo 29: `m` is prime to 29. -/
theorem not_dvd_of_unit (w : R14ˣ) {m : ℤ} (h : (29 : R14) ∣ (w : R14) - m) : ¬ (29 : ℤ) ∣ m := by
  intro hm
  have h1 := dvd_add h (twentyNine_dvd_intCast hm)
  rw [sub_add_cancel] at h1
  exact not_twentyNine_dvd_unit w h1

theorem exists_quot_rem (a : ℤ) : ∃ (q : ℤ) (r : ℕ), r < 29 ∧ a = q * 29 + r :=
  ⟨a / 29, (a % 29).toNat, by omega, by omega⟩

/-- Splitting the exponents of a word into multiples of 29 and remainders, in any commutative
group. -/''')
assert P ** N == 297558232675799463481
w(f'theorem word_split {{G : Type*}} [CommGroup G] (ε {gs} : G)')
w(f'    ({qs} : ℤ)')
w(f'    ({rs} : ℕ) :')
w(wrap([f'g{a} ^ (q{a} * 29 + (r{a} : ℤ))' for a in A], '        ', '    ε * (', ' * ', ') ='))
w(wrap([f'g{a} ^ q{a}' for a in A], '          ', '      ε * (', ' * ', ') ^ 29 *'))
w(wrap([f'g{a} ^ r{a}' for a in A], '          ', '        (', ' * ', ') := by'))
w("""  simp only [zpow_add, zpow_mul, zpow_natCast, zpow_ofNat, mul_pow]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- **The lemma on the known units**: an element of `C` that is congruent to a whole number
modulo 29 is a 29rd power. (At 19 this is the whole lemma, because there every unit is known to
be in the subgroup.) -/
theorem hlog : ∀ c ∈ C, (∃ k : ℤ, (29 : R14) ∣ (c : R14) - k) → ∃ v : R14ˣ, c = v ^ 29 := by
  rintro u hC ⟨k, hk⟩""")
w(f'  obtain ⟨ε, {", ".join(f"a{a}" for a in A)}, hε, hu⟩ := (mem_C_iff u).mp hC')
for a in A:
    w(f'  obtain ⟨q{a}, r{a}, hr{a}, rfl⟩ := exists_quot_rem a{a}')
w('  -- `u = ε · z²⁹ · η₂^r₂ ⋯ η₁₄^r₁₁`')
w('  obtain ⟨z, hz⟩ : ∃ z : R14ˣ,')
w(wrap([f'H{a} ^ r{a}' for a in A], '        ', '      u = ε * z ^ 29 * (', ' * ', ') :='))
w(wrap([f'H{a} ^ q{a}' for a in A], '      ', '    ⟨', ' * ', ','))
w('      by rw [hu, word_split]⟩')
w('  have hval : (u : R14) = (ε : R14) * (z : R14) ^ 29 *')
w(wrap([f'η{a} ^ r{a}' for a in A], '        ', '      (', ' * ', ') := by'))
w('    rw [hz]')
w(wrap(['Units.val_mul', 'Units.val_pow_eq_pow_val'] + [f'val_H{a}' for a in A], '      ',
       '    simp only [', ', ', ']'))
w('  -- `u²⁸ = (z²⁸)²⁹ · Π (η_a²⁸)^r_a` (the sign disappears)')
w('  have hpow : (u : R14) ^ 28 = ((z : R14) ^ 28) ^ 29 *')
w(wrap([f'(η{a} ^ 28) ^ r{a}' for a in A], '        ', '      (', ' * ', ') := by'))
w("""    rw [hval]
    rcases hε with rfl | rfl
    · rw [Units.val_one]
      ring
    · rw [Units.val_neg, Units.val_one]
      ring
  -- the cut logarithm of `u²⁸`, computed from the factors""")
w(wrap([f'(r{a} : ℤ) * V{a}' for a in A], '      ', '  have L : LogIs ((u : R14) ^ 28) (', ' + ',
       ') := by'))
w('    rw [hpow]')
w('    exact (logIs_pow_twentyNine (μ_dvd_pow_twentyEight_sub_one z)).mul_of_zero_left')
parts = (['(' * D + 'logIs_η2.pow r2).mul'] +
         [f'(logIs_η{a}.pow r{a})).mul' for a in A[1:-1]] + [f'(logIs_η{A[-1]}.pow r{A[-1]}))'])
w(wrap(parts, '        ', '      ', ' ', ''))
w("""  -- and computed from `u ≡ k` modulo 29
  have hk29 : ¬ (29 : ℤ) ∣ k := not_dvd_of_unit u hk
  have h1 : (29 : R14) ∣ (u : R14) ^ 28 - (k : R14) ^ 28 := hk.trans (sub_dvd_pow_sub_pow _ _ 28)
  have h2 : (29 : R14) ∣ (k : R14) ^ 28 - 1 := by
    have := twentyNine_dvd_intCast (pow_twentyEight_sub_one hk29)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h3 : (29 : R14) ∣ (u : R14) ^ 28 - 1 := by
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  have h4 : (29 : R14) ∣ ℓ ((u : R14) ^ 28) := Λ_dvd h3
  have h5 := (dvd_sub_right h4).mp L.2
  -- so the remainders vanish""")
w(f'  obtain ⟨{", ".join(["rfl"] * D)}⟩ :=')
w(f'    rem_eq_zero {" ".join(f"hr{a}" for a in A)} h5')
w("""  have hε29 : ε ^ 29 = ε := by
    rcases hε with rfl | rfl
    · rw [one_pow]
    · exact Odd.neg_one_pow (by decide)
  refine ⟨ε * z, ?_⟩
  rw [hz]
  simp only [pow_zero, mul_one]
  rw [mul_pow, hε29]

/-! ### The lemma on units -/

/-- **The lemma on units**: a unit that is congruent to a whole number modulo 29 is a
29rd power. From the lemma on `C` (`hlog`) and the three facts of `Units.lean`: every unit has a
power in `C` (`htors`), `C` is saturated at 29 (`hsat`), and `1` is the only 29rd root of `1`
(`hroot`). -/
theorem kummer (u : R14ˣ) (h : ∃ k : ℤ, (29 : R14) ∣ (u : R14) - k) : ∃ v : R14ˣ, u = v ^ 29 :=
  Fermat.Kummer.Saturation.kummer_of_saturated (p := 29) (by norm_num) C htors hsat hlog hroot
    u h

end Fermat.TwentyNine.Fourteen

#print axioms Fermat.TwentyNine.Fourteen.hlog
#print axioms Fermat.TwentyNine.Fourteen.kummer""")

text = '\n'.join(o) + '\n'
bad = [(n + 1, len(l)) for n, l in enumerate(text.split('\n')) if len(l) > 100]
assert not bad, bad
with open(OUT, 'w', encoding='utf-8') as f:
    f.write(text)
print('written', OUT, len(text.split('\n')) - 1, 'lines')
