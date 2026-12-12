#!/usr/bin/env python3
"""Writes Fermat/ThirtySeven/Eighteen/Kummer.lean: the lemma on units for the exponent 37, up
to the powers of one unit.

    python3 tools/gen_eighteen_kummer.py [output file]

Adapted from tools/gen_fifteen_kummer.py and tools/gen_fourteen_kummer.py (the same file for
fifteen components, exponent 31, and for fourteen, exponent 29). The first part has the same
structure and names: the number `μ`, the cut logarithm `Λ`, `ℓ`, `LogIs`, and the vectors
`V_a` of the known units. As at 29 the cut has odd degree (17 here), and the coefficients of
`Λ(x + y + xy) − Λ(x) − Λ(y)` are all positive.

**The second part is not that of the models, because 37 is an irregular prime.** The seventeen
vectors `V₂, …, V₁₈` have rank 16 modulo 37, not 17: there is one relation
`Σ_a r⁰_a·V_a ≡ 0` (`R0` below, with `r⁰₁₈ = 1`). So the lemma of the models ("an element of
`C` that is a whole number modulo 37 is a 37th power") is not proved here, and is believed to
be false: the unit `Eu = Π η_a^(r⁰_a)` is the expected counterexample. What is proved in its
place (`hlog_mod`): such an element is a power of `Eu` times a 37th power. The file
`Fermat/Kummer/SaturationIrregular.lean` carries that to all units (`kummer_mod`).

Three things are arranged differently from the models for the proof of `hlog_mod`: `rem_eq`
(in place of `rem_eq_zero`) needs no bounds on the remainders; the lemmas `kernel_split…` and
`split_finish`, which sort the powers at the end, are stated for the units of a commutative
ring and not for a commutative group (see the comment written in front of them: applied
through a group, Lean does not get through comparing products with explicit exponents); and the
end of `hlog_mod` is one application of these lemmas, with no rewriting inside products of
seventeen units. `Eu_sub_dvd` (the unit `Eu` is `−4` modulo 37) is an addition.

The numbers (the polynomial of `Λ_add`, the vectors `V_a`, the relation, the inverse of a
16 × 16 minor) are recomputed and checked here. The vectors are those that
experiments/path_x_log.py 37 prints, and the rank and the relation those of
experiments/path_aa_irregular.py 37 (its function `log_kernel` is called below and compared).
The search for an invertible minor of size 17 in path_x_log.py finds none at 37, as it must.
"""
import os
import sys
from math import lcm

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "experiments"))
from path_x_real import Real
from path_x_log import inv_mod_matrix
from path_aa_irregular import log_kernel
from path_y_saturation import solve_mod

P = 37
N = 18         # components
D = N - 1      # degree of the cut; also the number of units eta_2 .. eta_18
E = P - 1      # 36
DI = D - 1     # 16: the rank of the vectors, the size of the minor
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    ROOT, "Fermat", "ThirtySeven", "Eighteen", "Kummer.lean")

# --- the cut logarithm -------------------------------------------------------------------
M = lcm(*range(1, D + 1))
assert M == 12252240 and M % P != 0
LC = [(-1) ** (k + 1) * M // k for k in range(1, D + 1)]
assert LC == [12252240, -6126120, 4084080, -3063060, 2450448, -2042040, 1750320, -1531530,
              1361360, -1225224, 1113840, -1021020, 942480, -875160, 816816, -765765, 720720]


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
assert len(terms) == 153 and all(i + j >= N for (i, j), _ in terms)
assert all(c > 0 for _, c in terms)       # a cut of odd degree, as at 29: all positive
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
V = {2: [28, 21, 29, 3, 27, 2, 8, 17, 34, 4, 19, 35, 6, 18, 12, 15, 32, 23],
     3: [21, 7, 30, 15, 30, 17, 30, 24, 30, 13, 3, 35, 14, 30, 34, 32, 30, 12],
     4: [14, 12, 13, 32, 30, 29, 10, 25, 14, 1, 23, 17, 4, 24, 30, 27, 10, 18],
     5: [36, 8, 22, 30, 34, 8, 32, 20, 14, 28, 8, 35, 24, 8, 16, 12, 9, 26],
     6: [3, 5, 36, 33, 5, 32, 25, 10, 21, 34, 32, 1, 4, 32, 5, 12, 27, 16],
     7: [31, 13, 34, 20, 13, 11, 0, 19, 10, 33, 3, 23, 34, 29, 13, 7, 10, 30],
     8: [9, 35, 4, 16, 22, 32, 0, 27, 22, 18, 20, 21, 23, 22, 36, 8, 22, 33],
     9: [24, 5, 7, 8, 27, 12, 23, 36, 14, 20, 33, 13, 7, 10, 27, 19, 23, 25],
     10: [17, 20, 0, 25, 20, 36, 16, 12, 17, 18, 10, 6, 4, 5, 20, 31, 7, 32],
     11: [21, 25, 20, 19, 27, 31, 33, 32, 17, 6, 30, 5, 20, 17, 0, 12, 17, 1],
     12: [7, 24, 34, 2, 23, 7, 3, 5, 7, 25, 16, 30, 7, 22, 7, 20, 7, 13],
     13: [4, 28, 16, 0, 29, 25, 15, 20, 2, 11, 7, 14, 36, 25, 34, 22, 15, 30],
     14: [21, 15, 5, 0, 10, 15, 19, 17, 16, 14, 15, 1, 29, 15, 4, 28, 2, 33],
     15: [29, 5, 17, 23, 9, 29, 2, 13, 29, 21, 25, 28, 11, 1, 29, 15, 7, 3],
     16: [24, 30, 27, 7, 6, 24, 3, 17, 24, 26, 0, 18, 27, 4, 34, 14, 3, 8],
     17: [23, 1, 12, 3, 15, 22, 7, 33, 9, 21, 0, 8, 12, 22, 17, 35, 26, 30],
     18: [16, 8, 34, 10, 35, 29, 20, 3, 33, 18, 2, 31, 19, 25, 22, 5, 14, 9]}
# the relation between the seventeen vectors (exponents of eta_2 .. eta_18), unique up to a
# factor; the last entry is 1
R0 = [34, 1, 26, 10, 16, 10, 9, 7, 12, 9, 34, 26, 12, 33, 33, 7, 1]
# the inverse modulo 37 of the matrix of the first sixteen components of V_2 .. V_17 (rows)
INV = [[36, 6, 6, 7, 3, 6, 31, 22, 2, 10, 32, 19, 19, 23, 8, 33],
       [17, 22, 30, 29, 11, 36, 19, 4, 18, 12, 29, 19, 5, 23, 35, 1],
       [15, 6, 33, 24, 18, 29, 22, 10, 21, 35, 34, 9, 35, 7, 10, 21],
       [4, 6, 9, 9, 10, 13, 22, 33, 1, 34, 9, 11, 35, 25, 6, 16],
       [15, 28, 5, 6, 0, 36, 0, 6, 35, 11, 16, 15, 0, 24, 29, 36],
       [17, 18, 32, 29, 0, 26, 0, 25, 4, 15, 28, 7, 0, 26, 8, 1],
       [0, 9, 29, 0, 23, 31, 33, 20, 36, 22, 29, 19, 34, 1, 33, 29],
       [24, 24, 13, 17, 11, 1, 19, 23, 24, 12, 15, 19, 5, 30, 22, 34],
       [35, 11, 18, 14, 26, 22, 28, 29, 0, 34, 6, 9, 21, 30, 0, 11],
       [14, 25, 27, 13, 31, 5, 10, 25, 1, 17, 34, 11, 26, 25, 4, 15],
       [6, 1, 4, 32, 19, 8, 13, 27, 25, 14, 29, 17, 5, 5, 26, 16],
       [36, 35, 16, 7, 36, 3, 11, 34, 7, 11, 0, 3, 27, 27, 22, 15],
       [4, 13, 35, 3, 25, 15, 11, 5, 29, 34, 25, 19, 17, 23, 17, 19],
       [28, 22, 30, 1, 11, 18, 19, 36, 32, 12, 21, 19, 5, 23, 17, 1],
       [0, 27, 5, 13, 32, 21, 14, 5, 9, 8, 18, 9, 29, 36, 36, 10],
       [15, 1, 14, 6, 19, 19, 1, 4, 1, 19, 1, 11, 10, 25, 4, 26]]
assert len(V) == D and len(R0) == D and len(INV) == DI and all(len(r) == DI for r in INV)
# the vectors, recomputed: V_a = Λ(η_a^36 − 1) modulo 37
R = Real(P)
assert R.EXP == [1, 2, 4, 8, 16, 5, 10, 17, 3, 6, 12, 13, 11, 15, 7, 14, 9, 18]
for a in range(2, N + 1):
    z = R.sub(R.pow(R.eta(a), E), R.ONE)
    acc, pw_ = R.ZERO, R.ONE
    for c in LC:
        pw_ = R.mul(pw_, z)
        acc = R.add(acc, R.scal(c, pw_))
    assert [c % P for c in acc] == V[a], a
A = list(range(2, N + 1))        # 2..18
AI = A[:-1]                      # 2..17: the units whose vectors are independent
# the rank and the relation, recomputed, and compared with experiments/path_aa_irregular.py
ROWS = [V[a] for a in A]
RK, KER, ROWS_AA = log_kernel(P)
assert RK == DI and KER == [R0] and ROWS_AA == ROWS and R0[-1] == 1
assert solve_mod(ROWS, P)[0] == DI
for c in range(N):
    assert sum(r * V[a][c] for r, a in zip(R0, A)) % P == 0
# no minor of size 17 is invertible (so the search of path_x_log.py 37 must fail)
for skip in range(N):
    assert inv_mod_matrix([[V[a][c] for c in range(N) if c != skip] for a in A], P) is None
# the inverse matrix of the minor of the columns 0 to 15 of V_2 .. V_17, recomputed
assert INV == inv_mod_matrix([V[a][:DI] for a in AI], P)
# sum_c V_a[c] * INV[c][b] = [a = b] + 37 * Q[a, b] for a <= 17, and = -R0[b] + 37 * Q[18, b]
Q = {}
for ai, a in enumerate(A):
    for bi, b in enumerate(AI):
        s = sum(V[a][c] * INV[c][bi] for c in range(DI))
        d = (1 if a == b else 0) if a != N else -R0[bi]
        assert (s - d) % P == 0
        Q[(a, b)] = (s - d) // P

# the exceptional unit is a whole number modulo 37: Eu = -4 (the whole number c is the tuple
# (-c, ..., -c))
EU = R.ONE
for a, r in zip(A, R0):
    for _ in range(r):
        EU = R.mul(EU, R.eta(a))
EU_INT = -4
assert all((c + EU_INT) % P == 0 for c in EU)

sub = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')
sup = str.maketrans('0123456789', '⁰¹²³⁴⁵⁶⁷⁸⁹')
o = []
w = o.append

LAM_DOC = wrap([('' if k == 1 else ('− ' if LC[k - 1] < 0 else '+ ')) + f'{abs(LC[k - 1])}x' +
                ('' if k == 1 else str(k).translate(sup)) for k in range(1, D + 1)],
               '    ', '`Λ x = ', ' ', '`:')
EU_DOC = '·'.join(f'η{str(a).translate(sub)}' + ('' if r == 1 else str(r).translate(sup))
                  for a, r in zip(A, R0))
R0_DOC = wrap([str(r) for r in R0], '      ', '    r⁰ = (', ', ', ')')

w(f'''import Fermat.Kummer.SaturationIrregular
import Fermat.ThirtySeven.Eighteen.Units

/-!
# The lemma on units for the numbers with eighteen components, up to one unit

Generated by `tools/gen_eighteen_kummer.py`; change the generator, not this file.

The numbers are the 18-tuples of integers of `Fermat/ThirtySeven/Eighteen/Basic.lean`.
Everything in this file is built from whole numbers only: `ℤ`, `ℕ`, the 18-tuples, the group of
18-tuples that have an inverse, and (through `Units.lean`) the whole numbers modulo 149. No
real numbers, no number fields, no polynomials.

It stands, for the exponent 37, where `Fermat/ThirtyOne/Fifteen/Kummer.lean` (fifteen
components, exponent 31), `Fermat/TwentyNine/Fourteen/Kummer.lean` (fourteen components,
exponent 29) and `Fermat/TwentyThree/Eleven/Kummer.lean` (eleven components, exponent 23) stand
for theirs. Its first part follows them step by step with the same names. **Its second part
and its result are different, because 37 is an irregular prime.**

## What is proved, and what is not

**`kummer_mod`: a unit that is congruent to a whole number modulo 37 is a power of the one
unit `Eu` times a 37th power**, where

    Eu = {EU_DOC}

(`Eu`, `Eu_eq`).

At 23, 29 and 31 the corresponding files prove more: with `p` their exponent, a unit that is
congruent to a whole number modulo `p` is a `p`-th power. **For 37 that statement is not proved
here and is not claimed**: it is believed to be false, with `Eu` itself as the expected
counterexample. (`Eu` is congruent to `−4` modulo 37: `Eu_sub_dvd`, checked by the kernel.
That `Eu` is not a 37th power is not proved in this file.) What takes its place is the
statement above: the failure is confined to the powers of one explicit unit.

This is classical in substance. In the usual language: 37 is irregular because it divides the
numerator of the Bernoulli number `B₃₂`, and `Eu` is the unit that belongs to `B₃₂`: the
`p`-adic logarithm, which at a regular prime `p` separates the circular units modulo `p`-th
powers, has a kernel of dimension one on them at 37, generated by `Eu`. (Recalled, not proved
here: the statement about `B₃₂`, and that `Eu` is not a 37th power. Proved here: the relations
modulo 37 between the cut logarithms of the seventeen known units are the multiples of one
relation, `rem_eq`; hence an element of the subgroup `C` of the known units that is a whole
number modulo 37 is a power of `Eu` times a 37th power, `hlog_mod`.)

As at 23, 29 and 31 the proof does not use a list of all units, and none is proved here:
whether the subgroup `C` of the signed products of powers of `η₂, …, η₁₈` (`Units.lean`) is
the whole group of units is left open. The logarithm below proves the statement for the
elements of `C` (`hlog_mod`); `Units.lean` proves that every unit has a power in `C`
(`htors`), that `C` is saturated at 37 (`hsat`) and that `1` is the only 37th root of `1`
(`hroot`); and `Fermat.Kummer.Saturation.kummer_of_saturated_mod`
(`Fermat/Kummer/SaturationIrregular.lean`) puts the four together.

## How

**The number `μ`.** `μ = 2 − t₁` has norm 37, and `μ¹⁸ = 37·κ` for an 18-tuple `κ`
(`μ_pow_eighteen`, in `Basic.lean`): modulo 37, a multiple of `μ¹⁸` is zero. Every number is
congruent to a whole number modulo `μ` (`μ_dvd_sub`, in `Basic.lean`: each `t_k − 2` is a
multiple of `μ`), and for a unit that whole number is prime to 37, so its 36th power is `1`
modulo 37 (Fermat's little theorem, `pow_thirtySix_sub_one`): **`w³⁶ ≡ 1` modulo `μ` for every
unit `w`** (`μ_dvd_pow_thirtySix_sub_one`).

**The cut logarithm.**
{LAM_DOC}
12252240 times the series of `log (1 + x)`, cut after the seventeenth term (12252240 is the
least common multiple of `1, …, 17`; it is prime to 37). Every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 18 (`Λ_add`, an identity that holds in
any commutative ring). So if `μ` divides `x` and `y`, the difference is a multiple of `μ¹⁸`,
hence of 37 (`Λ_add_dvd`). With `ℓ w = Λ(w − 1)` this says: **on the numbers congruent to `1`
modulo `μ`, `ℓ` turns products into sums, modulo 37** (`ℓ_mul`, and `LogIs.mul`, `LogIs.pow`
for the bookkeeping). In particular `ℓ(w³⁷) ≡ 0`, and `ℓ(w) ≡ 0` when `w ≡ 1` modulo 37
(`Λ_dvd`).

**The seventeen vectors, of rank sixteen.** For the seventeen units `η₂, …, η₁₈` of
`Units.lean`, `ℓ(η_a³⁶)` is computed modulo 37 (`logIs_η2` … `logIs_η18`): the seventeen
18-tuples `V₂, …, V₁₈`. At a regular prime they would be independent modulo 37. **Here they are
not**: with

{R0_DOC}

for `a = 2, …, 18`, the combination `Σ_a r⁰_a·V_a` vanishes modulo 37 (computed by the
generator on all eighteen components; `r⁰₁₈ = 1`). The first sixteen, `V₂, …, V₁₇`, are
independent: the matrix of their first sixteen components is invertible modulo 37. So
(`rem_eq`) whole numbers `r₂, …, r₁₈` with `Σ r_a·V_a ≡ 0` modulo 37 have
`r_a ≡ r₁₈·r⁰_a` modulo 37 for `a = 2, …, 17`: the relations between the vectors are the
multiples of `r⁰`. (The proof multiplies by the inverse matrix; on the sixteen components it
uses, `V₁₈ ≡ −Σ_(a<18) r⁰_a·V_a` is part of the arithmetic that Lean checks.)

**The statement on `C`** (`hlog_mod`). An element of `C` is `u = ± z³⁷ · η₂^r₂ ⋯ η₁₈^r₁₈` with
natural numbers `r_a` (`mem_C_iff`, `word_split`). Then `u³⁶ = (z³⁶)³⁷ · Π (η_a³⁶)^r_a`, all
factors congruent to 1 modulo `μ`, so `ℓ(u³⁶) ≡ Σ r_a·V_a` modulo 37. On the other hand
`u ≡ k` modulo 37 with `k` prime to 37, so `u³⁶ ≡ k³⁶ ≡ 1` modulo 37 and `ℓ(u³⁶) ≡ 0`. Hence
`r_a = r₁₈·r⁰_a + 37·m_a` with whole numbers `m_a` (`a = 2, …, 17`), and
`Π η_a^r_a = Eu^r₁₈ · (Π η_a^m_a)³⁷` (`kernel_split`: commutativity, nothing else). So
`u = Eu^r₁₈ · (± z · Π η_a^m_a)³⁷`, because `(−1)³⁷ = −1`.

**The even degree.** As for fourteen components, the norm of eighteen components does not see
the sign (`Nm (−x) = Nm x`). The norm is used twice here (`μ_dvd_pow_thirtySix_sub_one`,
`not_thirtySeven_dvd_unit`), both times only through "a unit has norm `±1`". The sign of `u`
disappears in `u³⁶`, and `(−1)³⁷ = −1`. The cut has odd degree 17, and the coefficients of
`Λ(x + y + xy) − Λ(x) − Λ(y)` are all positive (as at 29, degree 13; at 23 and 31, degrees 10
and 14, they are all negative).

The polynomial of `Λ_add`, the vectors `V_a`, the relation `r⁰` and the inverse modulo 37 of
the matrix of the first sixteen components of `V₂, …, V₁₇` are computed outside Lean, by the
generator (the vectors are those of `experiments/path_x_log.py 37`, the rank and the relation
those of `experiments/path_aa_irregular.py 37`); every use of them is checked here.
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors
''')
w('''namespace Fermat.ThirtySeven.Eighteen

/-! ### The number `μ` -/

/-- `μ` divides 37 (37 is `μ¹⁸` times a unit). -/
theorem μ_dvd_thirtySeven : μ ∣ (37 : R18) := by
  have h := (μ_dvd_intCast 37).mpr (dvd_refl 37)
  rwa [Int.cast_ofNat] at h

/-- **Fermat's little theorem for 37**, by the thirty-six cases. -/
theorem pow_thirtySix_sub_one {c : ℤ} (h : ¬ (37 : ℤ) ∣ c) : (37 : ℤ) ∣ c ^ 36 - 1 := by
  have h0 : (37 : ℤ) ∣ c - c % 37 := ⟨c / 37, by omega⟩
  have h1 : (37 : ℤ) ∣ c ^ 36 - (c % 37) ^ 36 := h0.trans (sub_dvd_pow_sub_pow c (c % 37) 36)''')
w(wrap([f'c % 37 = {i}' for i in range(1, P)], '      ', '  have h2 : ', ' ∨ ', ' := by'))
w('''    omega
  have h3 : (37 : ℤ) ∣ (c % 37) ^ 36 - 1 := by''')
w(wrap(['h'] * E, '      ', '    rcases h2 with ', ' | ', ' <;>'))
w('''      rw [h] <;> decide +kernel
  have h4 := dvd_add h1 h3
  rwa [sub_add_sub_cancel] at h4

/-- A whole number divisible by 37 is divisible by 37 as an 18-tuple. -/
theorem thirtySeven_dvd_intCast {n : ℤ} (h : (37 : ℤ) ∣ n) : (37 : R18) ∣ (n : R18) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨(q : R18), by push_cast; ring⟩

/-- **The 36th power of a unit is congruent to 1 modulo `μ`.** -/
theorem μ_dvd_pow_thirtySix_sub_one (w : R18ˣ) : μ ∣ (w : R18) ^ 36 - 1 := by
  have hc := μ_dvd_sub (w : R18)
  generalize 2 * sumc (w : R18) = c at hc
  have h37 : ¬ (37 : ℤ) ∣ c := by
    intro h
    have h1 : μ ∣ (c : R18) := (μ_dvd_intCast c).mpr h
    have h2 : μ ∣ (w : R18) := by
      have := dvd_add hc h1
      rwa [sub_add_cancel] at this
    have h3 := Nm_dvd h2
    rw [Nm_μ] at h3
    rcases (isUnit_iff_Nm _).mp w.isUnit with h4 | h4 <;> rw [h4] at h3 <;> omega
  have h5 : μ ∣ (c : R18) ^ 36 - 1 := by
    have := (μ_dvd_intCast _).mpr (pow_thirtySix_sub_one h37)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h6 : μ ∣ (w : R18) ^ 36 - (c : R18) ^ 36 := hc.trans (sub_dvd_pow_sub_pow _ _ 36)
  have h7 := dvd_add h6 h5
  rwa [sub_add_sub_cancel] at h7

/-! ### The cut logarithm -/

-- `maxRecDepth`: a sum of seventeen products is nested deeper than the default limit allows
-- when Lean compiles the definition (the ten terms at 23 stay below it)
set_option maxRecDepth 30000 in
/-- 12252240 times the series of `log (1 + x)`, cut after the seventeenth term. -/
def Λ (x : R18) : R18 :=''')
w(wrap(lam_def, '    ', '  ', ' ', ''))
w('''
section

-- In this section every exponent is read as a natural number at once. Without this rule Lean
-- settles the type of each exponent by a default, one exponent in each round, and tries all
-- the others again in every round. For the 153 terms of `Λ_add` below (306 exponents; three
-- for each term in `Λ_add_dvd`) that takes more than the default limit of heartbeats (so it
-- did already for the 91 terms at 29 and the 105 at 31; the 55 terms at 23 stay below it).
local macro_rules | `($x ^ $y) => `(HPow.hPow $x ($y : ℕ))

/-- **The cut logarithm is additive up to terms of degree eighteen**: every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 18. (An identity between polynomials in
`x` and `y` with whole coefficients; it holds in any commutative ring.) -/
theorem Λ_add (x y : R18) :
    Λ (x + y + x * y) - Λ x - Λ y =''')
w(wrap(t_xy, '        ', '      ', ' + ', ' := by'))
w('''  simp only [Λ]
  ring

theorem Λ_zero : Λ 0 = 0 := by decide +kernel

/-- For multiples of `μ` the cut logarithm is additive modulo 37: every term of the difference
is a multiple of `μ¹⁸ = 37·κ`. -/
theorem Λ_add_dvd {x y : R18} (hx : μ ∣ x) (hy : μ ∣ y) :
    (37 : R18) ∣ Λ (x + y + x * y) - Λ x - Λ y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy''')
w(wrap(t_ab, '    ', '  refine ⟨κ * (', ' + ', '), ?_⟩'))
w('  rw [Λ_add]')
w(wrap(t_ab, '    ', '  linear_combination (', ' + ', ') *'))
w('''    μ_pow_eighteen

/-- The cut logarithm of a multiple of 37 is a multiple of 37. -/
theorem Λ_dvd {x : R18} (h : (37 : R18) ∣ x) : (37 : R18) ∣ Λ x := by
  obtain ⟨t, rfl⟩ := h''')
w(wrap(lam_dvd, '    ', '  refine ⟨', ' ', ', ?_⟩'))
w('''  simp only [Λ]
  ring

end

/-- The cut logarithm of `w`, for `w` congruent to 1 modulo `μ`. -/
def ℓ (w : R18) : R18 := Λ (w - 1)

/-- The numbers congruent to 1 modulo `μ` are closed under products. -/
theorem one_mod_mul {w w' : R18} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) : μ ∣ w * w' - 1 := by
  have e : w * w' - 1 = (w - 1) * w' + (w' - 1) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right h w') h'

/-- **On the numbers congruent to 1 modulo `μ`, the cut logarithm turns products into sums,
modulo 37.** -/
theorem ℓ_mul {w w' : R18} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) :
    (37 : R18) ∣ ℓ (w * w') - (ℓ w + ℓ w') := by
  have e : w * w' - 1 = (w - 1) + (w' - 1) + (w - 1) * (w' - 1) := by ring
  have h1 := Λ_add_dvd h h'
  rw [sub_sub] at h1
  simp only [ℓ]
  rw [e]
  exact h1

/-- `w` is congruent to 1 modulo `μ`, and its cut logarithm is congruent to `L` modulo 37. -/
def LogIs (w L : R18) : Prop := μ ∣ w - 1 ∧ (37 : R18) ∣ ℓ w - L

theorem LogIs.self {w : R18} (h : μ ∣ w - 1) : LogIs w (ℓ w) :=
  ⟨h, by rw [sub_self]; exact dvd_zero _⟩

theorem LogIs.mul {w w' L L' : R18} (h : LogIs w L) (h' : LogIs w' L') :
    LogIs (w * w') (L + L') := by
  obtain ⟨h1, t, ht⟩ := h
  obtain ⟨h1', t', ht'⟩ := h'
  obtain ⟨s, hs⟩ := ℓ_mul h1 h1'
  refine ⟨one_mod_mul h1 h1', t + t' + s, ?_⟩
  generalize ℓ (w * w') = A at hs ⊢
  linear_combination ht + ht' + hs

theorem LogIs.mul_of_zero_left {w w' L' : R18} (h : LogIs w 0) (h' : LogIs w' L') :
    LogIs (w * w') L' := by
  have h1 := h.mul h'
  rwa [zero_add] at h1

theorem LogIs.one (L : R18) : LogIs 1 ((0 : ℤ) * L) := by
  refine ⟨by rw [sub_self]; exact dvd_zero _, ?_⟩
  have e : ℓ 1 - ((0 : ℤ) : R18) * L = 0 := by
    simp only [ℓ, sub_self, Λ_zero, Int.cast_zero, zero_mul]
  rw [e]
  exact dvd_zero _

theorem LogIs.pow {w L : R18} (h : LogIs w L) (n : ℕ) : LogIs (w ^ n) ((n : ℤ) * L) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LogIs.one L
  | succ n ih =>
    have h1 := ih.mul h
    have e : (((n + 1 : ℕ) : ℤ) : R18) * L = ((n : ℤ) : R18) * L + L := by push_cast; ring
    rw [pow_succ, e]
    exact h1

/-- The cut logarithm of a 37th power is zero modulo 37. -/
theorem logIs_pow_thirtySeven {w : R18} (h : μ ∣ w - 1) : LogIs (w ^ 37) 0 := by
  obtain ⟨h1, t, ht⟩ := (LogIs.self h).pow 37
  refine ⟨h1, t + ℓ w, ?_⟩
  push_cast at ht
  generalize ℓ (w ^ 37) = A at ht ⊢
  linear_combination ht

/-! ### The seventeen vectors -/
''')
for a in A:
    w(f'/-- The cut logarithm of `η{str(a).translate(sub)}³⁶` modulo 37. -/')
    w(f'def V{a} : R18 := ⟨{", ".join(map(str, V[a]))}⟩')
w('\nset_option Elab.async false\n')
for a in A:
    w(f'theorem logIs_η{a} : LogIs (η{a} ^ 36) V{a} :=')
    w(f'  ⟨μ_dvd_pow_thirtySix_sub_one H{a}, (thirtySeven_dvd_iff _).mpr (by decide +kernel)⟩\n')

w('''/-- **The seventeen vectors have rank sixteen modulo 37, and their relations are the multiples
of `r⁰`.** The matrix of the first sixteen components of `V₂, …, V₁₇` is invertible modulo 37,
and on these components `V₁₈ ≡ −Σ_(a<18) r⁰_a·V_a`. So a combination of the seventeen vectors
that vanishes modulo 37 has its coefficients congruent to those of `r⁰`, times the last one.
(At the regular primes 23, 29, 31 the statement in this place, `rem_eq_zero`, says that the
vectors are independent. Here they are not.) -/''')
w(wrap([f'{{{" ".join(f"r{a}" for a in A)} : ℕ}}'], '    ', 'theorem rem_eq ', ' ', ''))
w(wrap([f'(r{a} : ℤ) * V{a}' for a in A], '      ', '    (h : (37 : R18) ∣ ', ' + ', ') :'))
w(wrap([f'(∃ m : ℤ, (r{a} : ℤ) = r{N} * {r} + 37 * m)' for a, r in zip(AI, R0)], '      ',
       '    ', ' ∧ ', ' := by'))
w(wrap([f'⟨k{c}, c{c}⟩' for c in range(DI)] + ['-⟩ :='], '      ', '  obtain ⟨', ', ', ''))
w('    (thirtySeven_dvd_iff _).mp h')
simps = ([f'add_x{c}' for c in range(DI)] + [f'intCast_mul_x{c}' for c in range(DI)] +
         [f'V{a}' for a in A])
w(wrap(simps, '    ', '  simp only [', ', ', '] at ' + ' '.join(f'c{c}' for c in range(DI))))
w('  -- the columns of the inverse matrix modulo 37')
for bi, b in enumerate(AI):
    w(f'  have e{b} : ∃ m : ℤ, (r{b} : ℤ) = r{N} * {R0[bi]} + 37 * m :=')
    w(wrap([f'{INV[c][bi]} * k{c}' for c in range(DI)], '      ', '    ⟨', ' + ', ' -'))
    w(wrap([f'{Q[(a, b)]} * r{a}' for a in A], '        ', '      (', ' + ', '), by'))
    w(wrap([f'{INV[c][bi]} * c{c}' for c in range(DI)], '        ',
           '      linear_combination ', ' + ', '⟩'))
w(wrap([f'e{b}' for b in AI], '    ', '  exact ⟨', ', ', '⟩'))

gs = ' '.join(f'g{a}' for a in A)
qs = ' '.join(f'q{a}' for a in A)
rs = ' '.join(f'r{a}' for a in A)
ms = ' '.join(f'm{a}' for a in AI)
assert P ** N == 16890053810563300749953435929
w('''
/-! ### The exceptional unit -/

-- `maxRecDepth`: as for the words `S0`, …, `S17` of `Units.lean` (30000 is not enough)
set_option maxRecDepth 60000 in''')
w(f'/-- **The exceptional unit**\n\n    {EU_DOC},\n')
w('''the product of the known units with the exponents of the relation `r⁰` between their
logarithms. Every element of `C` that is a whole number modulo 37 is a power of it times a
37th power (`hlog_mod`), and so is every unit with that property (`kummer_mod`). (Recalled, not
proved here: it is the unit that belongs to the Bernoulli number `B₃₂`, whose numerator 37
divides.) -/
def Eu : R18ˣ :=''')
w(wrap([f'H{a} ^ {r}' for a, r in zip(A, R0)], '    ', '  ', ' * ', ''))
w('''
/-- The exceptional unit, as the explicit product of powers of `η₂, …, η₁₈`. -/
theorem Eu_eq :''')
w(wrap([f'H{a} ^ {r}' for a, r in zip(A, R0)], '      ', '    Eu = ', ' * ', ' :='))
w('''  rfl

/-- **The exceptional unit is a whole number modulo 37**: `Eu ≡ −4`. So `Eu` satisfies the
hypothesis of `kummer_mod`. (Whether it is a 37th power is not decided in this file.) -/
theorem Eu_sub_dvd : (37 : R18) ∣ (Eu : R18) - ((-4 : ℤ) : R18) :=
  (thirtySeven_dvd_iff _).mpr (by decide +kernel)

theorem Eu_mem_C : Eu ∈ C := by
  rw [Eu_eq, mem_C_iff]''')
w(wrap([f'{r}' for r in R0], '    ', '  refine ⟨1, ', ', ', ', Or.inl rfl, ?_⟩'))
w('''  rw [one_mul]
  simp only [zpow_ofNat, pow_one]

/-! ### The statement on the known units -/

/-- Thirty-seven does not divide a unit. -/
theorem not_thirtySeven_dvd_unit (w : R18ˣ) : ¬ (37 : R18) ∣ (w : R18) := by
  intro h
  have h1 : IsUnit (37 : R18) := isUnit_of_dvd_unit h w.isUnit
  have h2 := (isUnit_iff_Nm _).mp h1
  have h3 : Nm (37 : R18) = 16890053810563300749953435929 := by decide +kernel
  omega

/-- A unit that is congruent to the whole number `m` modulo 37: `m` is prime to 37. -/
theorem not_dvd_of_unit (w : R18ˣ) {m : ℤ} (h : (37 : R18) ∣ (w : R18) - m) : ¬ (37 : ℤ) ∣ m := by
  intro hm
  have h1 := dvd_add h (thirtySeven_dvd_intCast hm)
  rw [sub_add_cancel] at h1
  exact not_thirtySeven_dvd_unit w h1

theorem exists_quot_rem (a : ℤ) : ∃ (q : ℤ) (r : ℕ), r < 37 ∧ a = q * 37 + r :=
  ⟨a / 37, (a % 37).toNat, by omega, by omega⟩

/-- Splitting one exponent into a multiple of 37 and a remainder. -/
theorem word_split_base {G : Type*} [CommGroup G] (g : G) (q : ℤ) (r : ℕ) :
    g ^ (q * 37 + (r : ℤ)) = (g ^ q) ^ 37 * g ^ r := by
  rw [zpow_add, zpow_mul, zpow_natCast, zpow_ofNat]

/-- One more factor in a product that is already split. -/
theorem word_split_step {G : Type*} [CommGroup G] {X A B : G} (h : X = A ^ 37 * B) (g : G)
    (q : ℤ) (r : ℕ) : X * g ^ (q * 37 + (r : ℤ)) = (A * g ^ q) ^ 37 * (B * g ^ r) := by
  rw [h, word_split_base, mul_pow, mul_mul_mul_comm]

/-- Splitting the exponents of a word into multiples of 37 and remainders, in any commutative
group. (One factor after the other, with `word_split_step`, as at 31.) -/''')
w(wrap([f'theorem word_split {{G : Type*}} [CommGroup G] (ε {gs} : G)'], '    ', '', ' ', ''
       ) if len(f'theorem word_split {{G : Type*}} [CommGroup G] (ε {gs} : G)') <= 100 else
  f'theorem word_split {{G : Type*}} [CommGroup G]\n    (ε {gs} : G)')
w(f'    ({qs} : ℤ)')
w(f'    ({rs} : ℕ) :')
w(wrap([f'g{a} ^ (q{a} * 37 + (r{a} : ℤ))' for a in A], '        ', '    ε * (', ' * ', ') ='))
w(wrap([f'g{a} ^ q{a}' for a in A], '          ', '      ε * (', ' * ', ') ^ 37 *'))
w(wrap([f'g{a} ^ r{a}' for a in A], '          ', '        (', ' * ', ') := by'))
w('  rw [mul_assoc ε]')
w('  congr 1')
w(f'  have h{A[0]} := word_split_base g{A[0]} q{A[0]} r{A[0]}')
for a in A[1:-1]:
    w(f'  have h{a} := word_split_step h{a - 1} g{a} q{a} r{a}')
w(f'  exact word_split_step h{A[-1] - 1} g{A[-1]} q{A[-1]} r{A[-1]}')
w('''
/-! The four lemmas that follow are stated for the units of an arbitrary commutative ring `R`,
not for an arbitrary commutative group as `word_split` is. The reason is practical. Applied to
the units of `R18` through "a commutative group", a product with explicit exponents such as
`H2 ^ 34 * H3 ^ 1 * …` is written with the group structure reached by another road than the one
Lean takes when it reads the same product directly, and Lean has to check that the two agree.
With explicit exponents it does not get through that check (measured: for a product of three
such powers it already passes the default limit of 200000 heartbeats). Applied through "the
units of a commutative ring", the two ways of writing coincide and there is nothing to check.
(`word_split` has only exponents that are variables, and is used by rewriting; that works as
in the models.) -/

/-- One exponent that is `n·e` up to a multiple of 37: the power is a power of `g ^ e` times a
37th power. -/
theorem kernel_split_base {R : Type*} [CommRing R] (g : Rˣ) (n e r : ℕ) (m : ℤ)
    (h : (r : ℤ) = n * e + 37 * m) : g ^ r = (g ^ e) ^ n * (g ^ m) ^ 37 := by
  rw [← zpow_natCast g r, h, zpow_add, ← pow_mul, ← zpow_natCast g (e * n), Nat.cast_mul,
    mul_comm (e : ℤ), ← zpow_natCast (g ^ m) 37, ← zpow_mul, mul_comm m]
  rfl

/-- One more factor in a product that is already split in this way. -/
theorem kernel_split_step {R : Type*} [CommRing R] {X A B : Rˣ} {n : ℕ}
    (hX : X = A ^ n * B ^ 37) (g : Rˣ) (e r : ℕ) (m : ℤ) (h : (r : ℤ) = n * e + 37 * m) :
    X * g ^ r = (A * g ^ e) ^ n * (B * g ^ m) ^ 37 := by
  rw [hX, kernel_split_base g n e r m h, mul_pow, mul_pow, mul_mul_mul_comm]

/-- The last factor, whose exponent is `n` itself. -/
theorem kernel_split_last {R : Type*} [CommRing R] {X A B : Rˣ} {n : ℕ}
    (hX : X = A ^ n * B ^ 37) (g : Rˣ) : X * g ^ n = (A * g ^ 1) ^ n * B ^ 37 := by
  rw [hX, pow_one, mul_pow]
  exact mul_right_comm _ _ _

/-- Putting the two splittings together: `u = ε·z³⁷·X` and `X = A^n·B³⁷` give
`u = A^n·(ε·z·B)³⁷` when `ε³⁷ = ε`. -/
theorem split_finish {R : Type*} [CommRing R] {u ε z X A B : Rˣ} {n : ℕ}
    (hu : u = ε * z ^ 37 * X) (hX : X = A ^ n * B ^ 37) (hε : ε ^ 37 = ε) :
    u = A ^ n * (ε * z * B) ^ 37 := by
  rw [hu, hX, mul_pow, mul_pow, hε]
  exact mul_left_comm _ _ _

/-- **Exponents that follow the relation `r⁰` modulo 37**: for seventeen units of a commutative
ring, a product of powers whose exponents are `r₁₈·r⁰_a` up to multiples of 37 is the `r₁₈`-th
power of the product `A` with the exponents `r⁰_a`, times a 37th power. (One factor after the
other, as in `word_split`. The product `A` comes with its equation, so that the lemma applies
to `Eu` under its name.) -/''')
w(f'theorem kernel_split {{R : Type*}} [CommRing R] {{A : Rˣ}}\n    ({gs} : Rˣ)')
w(wrap([f'g{a} ^ {r}' for a, r in zip(A, R0)], '      ', '    (hA : A = ', ' * ', ')'))
w(f'    ({rs} : ℕ)')
w(f'    ({ms} : ℤ)')
w(wrap([f'(e{a} : (r{a} : ℤ) = r{N} * {r} + 37 * m{a})' for a, r in zip(AI, R0)], '    ',
       '    ', ' ', ' :'))
w(wrap([f'g{a} ^ r{a}' for a in A], '        ', '    ', ' * ', ' ='))
w(wrap([f'g{a} ^ m{a}' for a in AI], '        ', f'      A ^ r{N} * (', ' * ', ') ^ 37 := by'))
w('  subst hA')
w(f'  have h{A[0]} := kernel_split_base g{A[0]} r{N} {R0[0]} r{A[0]} m{A[0]} e{A[0]}')
for a, r in list(zip(A, R0))[1:-1]:
    w(f'  have h{a} := kernel_split_step h{a - 1} g{a} {r} r{a} m{a} e{a}')
w(f'  exact kernel_split_last h{A[-1] - 1} g{A[-1]}')
w("""
/-- **The statement on the known units**: an element of `C` that is congruent to a whole number
modulo 37 is a power of the exceptional unit `Eu` times a 37th power. (At the regular primes
23, 29 and 31 the statement in this place, `hlog`, has no `Eu`. Here the logarithm has a kernel
of dimension one on `C` modulo 37th powers, generated by `Eu`.) -/
theorem hlog_mod : ∀ c ∈ C, (∃ k : ℤ, (37 : R18) ∣ (c : R18) - k) →
    ∃ (a : ℕ) (v : R18ˣ), c = Eu ^ a * v ^ 37 := by
  rintro u hC ⟨k, hk⟩""")
w(wrap([f'a{a}' for a in A], '    ', '  obtain ⟨ε, ', ', ', ', hε, hu⟩ :='))
w('    (mem_C_iff u).mp hC')
for a in A:
    w(f'  obtain ⟨q{a}, r{a}, -, rfl⟩ := exists_quot_rem a{a}')
w('  -- `u = ε · z³⁷ · η₂^r₂ ⋯ η₁₈^r₁₈`')
w('  obtain ⟨z, hz⟩ : ∃ z : R18ˣ,')
w(wrap([f'H{a} ^ r{a}' for a in A], '        ', '      u = ε * z ^ 37 * (', ' * ', ') :='))
w(wrap([f'H{a} ^ q{a}' for a in A], '      ', '    ⟨', ' * ', ','))
w('      by rw [hu, word_split]⟩')
w('  have hval : (u : R18) = (ε : R18) * (z : R18) ^ 37 *')
w(wrap([f'η{a} ^ r{a}' for a in A], '        ', '      (', ' * ', ') := by'))
w('    rw [hz]')
w(wrap(['Units.val_mul', 'Units.val_pow_eq_pow_val'] + [f'val_H{a}' for a in A], '      ',
       '    simp only [', ', ', ']'))
w('  -- `u³⁶ = (z³⁶)³⁷ · Π (η_a³⁶)^r_a` (the sign disappears)')
w('  have hpow : (u : R18) ^ 36 = ((z : R18) ^ 36) ^ 37 *')
w(wrap([f'(η{a} ^ 36) ^ r{a}' for a in A], '        ', '      (', ' * ', ') := by'))
w("""    rw [hval]
    rcases hε with rfl | rfl
    · rw [Units.val_one]
      ring
    · rw [Units.val_neg, Units.val_one]
      ring
  -- the cut logarithm of `u³⁶`, computed from the factors""")
w(wrap([f'(r{a} : ℤ) * V{a}' for a in A], '      ', '  have L : LogIs ((u : R18) ^ 36) (', ' + ',
       ') := by'))
w('    rw [hpow]')
w('    exact (logIs_pow_thirtySeven (μ_dvd_pow_thirtySix_sub_one z)).mul_of_zero_left')
parts = (['(' * D + 'logIs_η2.pow r2).mul'] +
         [f'(logIs_η{a}.pow r{a})).mul' for a in A[1:-1]] + [f'(logIs_η{A[-1]}.pow r{A[-1]}))'])
w(wrap(parts, '        ', '      ', ' ', ''))
w("""  -- and computed from `u ≡ k` modulo 37
  have hk37 : ¬ (37 : ℤ) ∣ k := not_dvd_of_unit u hk
  have h1 : (37 : R18) ∣ (u : R18) ^ 36 - (k : R18) ^ 36 := hk.trans (sub_dvd_pow_sub_pow _ _ 36)
  have h2 : (37 : R18) ∣ (k : R18) ^ 36 - 1 := by
    have := thirtySeven_dvd_intCast (pow_thirtySix_sub_one hk37)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h3 : (37 : R18) ∣ (u : R18) ^ 36 - 1 := by
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  have h4 : (37 : R18) ∣ ℓ ((u : R18) ^ 36) := Λ_dvd h3
  have h5 := (dvd_sub_right h4).mp L.2
  -- so the remainders follow the relation `r⁰`, up to multiples of 37""")
w(wrap([f'⟨m{a}, e{a}⟩' for a in AI], '    ', '  obtain ⟨', ', ', '⟩ :='))
w('    rem_eq h5')
w('  -- and the product of the powers is a power of `Eu` times a 37th power')
w(wrap([f'H{a}' for a in A] + ['Eu_eq'] + [f'r{a}' for a in A] + [f'm{a}' for a in AI] +
       [f'e{a}' for a in AI], '    ', '  have hB := kernel_split ', ' ', ''))
w("""  have hε37 : ε ^ 37 = ε := by
    rcases hε with rfl | rfl
    · rw [one_pow]
    · exact Odd.neg_one_pow (by decide)""")
w(f"""  exact ⟨r{N}, _, split_finish hz hB hε37⟩

/-! ### The lemma on units, up to the powers of one unit -/

/-- **The lemma on units at the irregular prime 37**: a unit that is congruent to a whole number
modulo 37 is a power of the exceptional unit `Eu` times a 37th power. From the statement on `C`
(`hlog_mod`) and the three facts of `Units.lean`: every unit has a power in `C` (`htors`), `C`
is saturated at 37 (`hsat`), and `1` is the only 37th root of `1` (`hroot`). (The power of `Eu`
cannot be left out: see the head of this file.) -/
theorem kummer_mod (u : R18ˣ) (h : ∃ k : ℤ, (37 : R18) ∣ (u : R18) - k) :
    ∃ (a : ℕ) (v : R18ˣ), u = Eu ^ a * v ^ 37 :=
  Fermat.Kummer.Saturation.kummer_of_saturated_mod (p := 37) (by norm_num) C Eu htors hsat
    hlog_mod hroot u h

end Fermat.ThirtySeven.Eighteen

#print axioms Fermat.ThirtySeven.Eighteen.Eu_sub_dvd
#print axioms Fermat.ThirtySeven.Eighteen.rem_eq
#print axioms Fermat.ThirtySeven.Eighteen.hlog_mod
#print axioms Fermat.ThirtySeven.Eighteen.kummer_mod""")

text = '\n'.join(o) + '\n'
bad = [(n + 1, len(l)) for n, l in enumerate(text.split('\n')) if len(l) > 100]
assert not bad, bad
with open(OUT, 'w', encoding='utf-8') as f:
    f.write(text)
print('written', OUT, len(text.split('\n')) - 1, 'lines')
