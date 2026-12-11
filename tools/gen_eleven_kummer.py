#!/usr/bin/env python3
"""Writes Fermat/TwentyThree/Eleven/Kummer.lean: the lemma on units for the exponent 23.

    python3 tools/gen_eleven_kummer.py [output file]

Adapted from tools/gen_nine_kummer.py (the same file for nine components, exponent 19). The one
change of substance: at 19 the lemma starts from the list of all units; here the logarithm
proves it on the subgroup `C` of the known units (`hlog`), and
`Fermat/Kummer/Saturation.lean` carries it to all units. The numbers (the polynomial of
`Λ_add`, the vectors `V_a`, the inverse matrix) are recomputed and checked here; they are those
of experiments/path_x_log.py 23.
"""
import os
import sys
from math import lcm

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "experiments"))
from path_x_real import Real

P = 23
N = 11         # components
D = N - 1      # degree of the cut
E = P - 1      # 22
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    ROOT, "Fermat", "TwentyThree", "Eleven", "Kummer.lean")

# --- the cut logarithm -------------------------------------------------------------------
M = lcm(*range(1, D + 1))
assert M == 2520
LC = [(-1) ** (k + 1) * M // k for k in range(1, D + 1)]
assert LC == [2520, -1260, 840, -630, 504, -420, 360, -315, 280, -252]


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
assert len(terms) == 55 and all(i + j >= N for (i, j), _ in terms)
assert all(c < 0 for _, c in terms)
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
V = {2: [22, 7, 14, 10, 18, 20, 2, 3, 17, 12, 13], 3: [12, 13, 9, 11, 14, 9, 9, 21, 16, 15, 9],
     4: [11, 20, 13, 17, 9, 7, 20, 0, 19, 15, 7], 5: [5, 2, 12, 21, 20, 0, 2, 1, 16, 19, 17],
     6: [14, 16, 3, 0, 4, 8, 16, 12, 3, 10, 6], 7: [11, 16, 5, 1, 20, 4, 10, 17, 5, 22, 4],
     8: [14, 14, 2, 7, 8, 14, 11, 10, 14, 12, 9], 9: [21, 11, 2, 3, 0, 21, 22, 7, 4, 6, 18],
     10: [18, 1, 19, 12, 7, 18, 22, 3, 19, 13, 6], 11: [9, 13, 5, 3, 21, 20, 6, 11, 10, 1, 16]}
INV = [[20, 21, 10, 12, 11, 2, 5, 15, 19, 11], [9, 8, 6, 1, 16, 13, 3, 3, 16, 13],
       [21, 4, 3, 16, 14, 18, 13, 5, 5, 1], [13, 1, 15, 4, 1, 16, 9, 16, 17, 6],
       [1, 13, 4, 6, 20, 3, 6, 21, 9, 4], [3, 2, 19, 17, 17, 22, 18, 19, 20, 14],
       [14, 17, 7, 22, 6, 19, 7, 6, 22, 10], [19, 5, 9, 20, 18, 8, 22, 2, 10, 7],
       [17, 7, 20, 7, 10, 20, 10, 22, 15, 19], [4, 18, 2, 3, 21, 12, 12, 11, 13, 8]]
# the vectors, recomputed: V_a = Λ(η_a^22 − 1) modulo 23
R = Real(P)
assert R.EXP == [1, 5, 2, 10, 4, 3, 8, 6, 7, 11, 9]
for a in range(2, N + 1):
    z = R.sub(R.pow(R.eta(a), E), R.ONE)
    acc, pw_ = R.ZERO, R.ONE
    for c in LC:
        pw_ = R.mul(pw_, z)
        acc = R.add(acc, R.scal(c, pw_))
    assert [c % P for c in acc] == V[a], a
A = list(range(2, N + 1))        # 2..9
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

w('''import Fermat.TwentyThree.Eleven.Units

/-!
# The lemma on units for the numbers with eleven components

Generated by `tools/gen_eleven_kummer.py`; change the generator, not this file.

The numbers are the 11-tuples of integers of `Fermat/TwentyThree/Eleven/Basic.lean`. Everything
in this file is built from whole numbers only: `ℤ`, `ℕ`, the 11-tuples, the group of 11-tuples
that have an inverse, and (through `Units.lean`) the whole numbers modulo 47. No real numbers,
no number fields, no polynomials.

It is the companion, for the exponent 23, of `Fermat/Nineteen/Nine/Kummer.lean` (nine
components, exponent 19), of `Fermat/Seventeen/Eight/Kummer.lean` and of
`Fermat/Thirteen/Six/Kummer.lean`, and follows the first step by step with the same names, up
to the last section.

## What is proved

**`kummer` (the lemma on units): a unit that is congruent to a whole number modulo 23 is a
23rd power.**

This is classical: it is Kummer's lemma for the regular prime 23, usually proved with `p`-adic
logarithms or with Bernoulli numbers, together with the fact that the index of the circular
units in all units is prime to 23.

**Unlike at 13, 17 and 19, the proof does not use a list of all units, and none is proved
here**: whether the subgroup `C` of the signed products of powers of `η₂, …, η₁₁`
(`Units.lean`) is the whole group of units is left open. The logarithm below proves the lemma
for the elements of `C` (`hlog`); `Units.lean` proves that every unit has a power in `C`
(`htors`), that `C` is saturated at 23 (`hsat`) and that `1` is the only 23rd root of `1`
(`hroot`); and `Fermat.Kummer.Saturation.kummer_of_saturated` puts the four together: for a
unit `u ≡ k` with `u^m ∈ C`, `m = 23^a·m'`, the power `u^m'` is still congruent to a whole
number, its `23^a`-th power is in `C`, so by saturation and the absence of roots of one it is
in `C` itself, hence a 23rd power by `hlog`; and `m'` is prime to 23.

## How

**The number `μ`.** `μ = 2 − t₁` has norm 23, and `μ¹¹ = 23·κ` for an 11-tuple `κ`
(`μ_pow_eleven`, in `Basic.lean`): modulo 23, a multiple of `μ¹¹` is zero. Every number is
congruent to a whole number modulo `μ` (`μ_dvd_sub`, in `Basic.lean`: each `t_k − 2` is a
multiple of `μ`), and for a unit that whole number is prime to 23, so its 22nd power is `1`
modulo 23 (Fermat's little theorem, `pow_twentyTwo_sub_one`): **`w²² ≡ 1` modulo `μ` for every
unit `w`** (`μ_dvd_pow_twentyTwo_sub_one`).

**The cut logarithm.**
`Λ x = 2520x − 1260x² + 840x³ − 630x⁴ + 504x⁵ − 420x⁶ + 360x⁷ − 315x⁸ + 280x⁹ − 252x¹⁰`. Every
term of `Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 11 (`Λ_add`, an identity that
holds in any commutative ring). So if `μ` divides `x` and `y`, the difference is a multiple of
`μ¹¹`, hence of 23 (`Λ_add_dvd`). With `ℓ w = Λ(w − 1)` this says: **on the numbers congruent to
`1` modulo `μ`, `ℓ` turns products into sums, modulo 23** (`ℓ_mul`, and `LogIs.mul`, `LogIs.pow`
for the bookkeeping). In particular `ℓ(w²³) ≡ 0`, and `ℓ(w) ≡ 0` when `w ≡ 1` modulo 23
(`Λ_dvd`).

**The ten vectors.** For the ten units `η₂, …, η₁₁` of `Units.lean`, `ℓ(η_a²²)` is computed
modulo 23 (`logIs_η2` … `logIs_η11`): the ten 11-tuples `V₂, …, V₁₁`. They are independent
modulo 23: whole numbers `r₂, …, r₁₁` between 0 and 22 with `Σ r_a·V_a ≡ 0` are all zero
(`rem_eq_zero`).

**The lemma on `C`** (`hlog`). An element of `C` is `u = ± z²³ · η₂^r₂ ⋯ η₁₁^r₁₁` with
`0 ≤ r_a < 23` (`mem_C_iff`, `word_split`). Then `u²² = (z²²)²³ · Π (η_a²²)^r_a`, all factors
congruent to 1 modulo `μ`, so `ℓ(u²²) ≡ Σ r_a·V_a` modulo 23. On the other hand `u ≡ k` modulo 23
with `k` prime to 23, so `u²² ≡ k²² ≡ 1` modulo 23 and `ℓ(u²²) ≡ 0`. Hence every `r_a` is zero
and `u = ± z²³ = (± z)²³`.

The polynomial of `Λ_add`, the vectors `V_a` and the inverse modulo 23 of the matrix of their
first ten components are printed by `experiments/path_x_log.py 23` (computed outside Lean;
every use of them is checked here).
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.TwentyThree.Eleven

/-! ### The number `μ` -/

/-- `μ` divides 23 (23 is `μ¹¹` times a unit). -/
theorem μ_dvd_twentyThree : μ ∣ (23 : R11) := by
  have h := (μ_dvd_intCast 23).mpr (dvd_refl 23)
  rwa [Int.cast_ofNat] at h

/-- **Fermat's little theorem for 23**, by the twenty-two cases. -/
theorem pow_twentyTwo_sub_one {c : ℤ} (h : ¬ (23 : ℤ) ∣ c) : (23 : ℤ) ∣ c ^ 22 - 1 := by
  have h0 : (23 : ℤ) ∣ c - c % 23 := ⟨c / 23, by omega⟩
  have h1 : (23 : ℤ) ∣ c ^ 22 - (c % 23) ^ 22 := h0.trans (sub_dvd_pow_sub_pow c (c % 23) 22)''')
w(wrap([f'c % 23 = {i}' for i in range(1, P)], '      ', '  have h2 : ', ' ∨ ', ' := by'))
w('''    omega
  have h3 : (23 : ℤ) ∣ (c % 23) ^ 22 - 1 := by''')
w(wrap(['h'] * E, '      ', '    rcases h2 with ', ' | ', ' <;>'))
w('''      rw [h] <;> decide +kernel
  have h4 := dvd_add h1 h3
  rwa [sub_add_sub_cancel] at h4

/-- A whole number divisible by 23 is divisible by 23 as an 11-tuple. -/
theorem twentyThree_dvd_intCast {n : ℤ} (h : (23 : ℤ) ∣ n) : (23 : R11) ∣ (n : R11) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨(q : R11), by push_cast; ring⟩

/-- **The 22nd power of a unit is congruent to 1 modulo `μ`.** -/
theorem μ_dvd_pow_twentyTwo_sub_one (w : R11ˣ) : μ ∣ (w : R11) ^ 22 - 1 := by
  have hc := μ_dvd_sub (w : R11)
  generalize 2 * sumc (w : R11) = c at hc
  have h23 : ¬ (23 : ℤ) ∣ c := by
    intro h
    have h1 : μ ∣ (c : R11) := (μ_dvd_intCast c).mpr h
    have h2 : μ ∣ (w : R11) := by
      have := dvd_add hc h1
      rwa [sub_add_cancel] at this
    have h3 := Nm_dvd h2
    rw [Nm_μ] at h3
    rcases (isUnit_iff_Nm _).mp w.isUnit with h4 | h4 <;> rw [h4] at h3 <;> omega
  have h5 : μ ∣ (c : R11) ^ 22 - 1 := by
    have := (μ_dvd_intCast _).mpr (pow_twentyTwo_sub_one h23)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h6 : μ ∣ (w : R11) ^ 22 - (c : R11) ^ 22 := hc.trans (sub_dvd_pow_sub_pow _ _ 22)
  have h7 := dvd_add h6 h5
  rwa [sub_add_sub_cancel] at h7

/-! ### The cut logarithm -/

/-- 2520 times the series of `log (1 + x)`, cut after the tenth term. -/
def Λ (x : R11) : R11 :=''')
w(wrap(lam_def, '    ', '  ', ' ', ''))
w('''
/-- **The cut logarithm is additive up to terms of degree eleven**: every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 11. (An identity between polynomials in
`x` and `y` with whole coefficients; it holds in any commutative ring.) -/
theorem Λ_add (x y : R11) :
    Λ (x + y + x * y) - Λ x - Λ y =''')
w(wrap(t_xy, '        ', '      -(', ' + ', ') := by'))
w('''  simp only [Λ]
  ring

theorem Λ_zero : Λ 0 = 0 := by decide +kernel

/-- For multiples of `μ` the cut logarithm is additive modulo 23: every term of the difference
is a multiple of `μ¹¹ = 23·κ`. -/
theorem Λ_add_dvd {x y : R11} (hx : μ ∣ x) (hy : μ ∣ y) :
    (23 : R11) ∣ Λ (x + y + x * y) - Λ x - Λ y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy''')
w(wrap(t_ab, '    ', '  refine ⟨κ * -(', ' + ', '), ?_⟩'))
w('  rw [Λ_add]')
w(wrap(t_ab, '    ', '  linear_combination (-(', ' + ', ')) *'))
w('''    μ_pow_eleven

/-- The cut logarithm of a multiple of 23 is a multiple of 23. -/
theorem Λ_dvd {x : R11} (h : (23 : R11) ∣ x) : (23 : R11) ∣ Λ x := by
  obtain ⟨t, rfl⟩ := h''')
w(wrap(lam_dvd, '    ', '  refine ⟨', ' ', ', ?_⟩'))
w('''  simp only [Λ]
  ring

/-- The cut logarithm of `w`, for `w` congruent to 1 modulo `μ`. -/
def ℓ (w : R11) : R11 := Λ (w - 1)

/-- The numbers congruent to 1 modulo `μ` are closed under products. -/
theorem one_mod_mul {w w' : R11} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) : μ ∣ w * w' - 1 := by
  have e : w * w' - 1 = (w - 1) * w' + (w' - 1) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right h w') h'

/-- **On the numbers congruent to 1 modulo `μ`, the cut logarithm turns products into sums,
modulo 23.** -/
theorem ℓ_mul {w w' : R11} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) :
    (23 : R11) ∣ ℓ (w * w') - (ℓ w + ℓ w') := by
  have e : w * w' - 1 = (w - 1) + (w' - 1) + (w - 1) * (w' - 1) := by ring
  have h1 := Λ_add_dvd h h'
  rw [sub_sub] at h1
  simp only [ℓ]
  rw [e]
  exact h1

/-- `w` is congruent to 1 modulo `μ`, and its cut logarithm is congruent to `L` modulo 23. -/
def LogIs (w L : R11) : Prop := μ ∣ w - 1 ∧ (23 : R11) ∣ ℓ w - L

theorem LogIs.self {w : R11} (h : μ ∣ w - 1) : LogIs w (ℓ w) :=
  ⟨h, by rw [sub_self]; exact dvd_zero _⟩

theorem LogIs.mul {w w' L L' : R11} (h : LogIs w L) (h' : LogIs w' L') :
    LogIs (w * w') (L + L') := by
  obtain ⟨h1, t, ht⟩ := h
  obtain ⟨h1', t', ht'⟩ := h'
  obtain ⟨s, hs⟩ := ℓ_mul h1 h1'
  refine ⟨one_mod_mul h1 h1', t + t' + s, ?_⟩
  generalize ℓ (w * w') = A at hs ⊢
  linear_combination ht + ht' + hs

theorem LogIs.mul_of_zero_left {w w' L' : R11} (h : LogIs w 0) (h' : LogIs w' L') :
    LogIs (w * w') L' := by
  have h1 := h.mul h'
  rwa [zero_add] at h1

theorem LogIs.one (L : R11) : LogIs 1 ((0 : ℤ) * L) := by
  refine ⟨by rw [sub_self]; exact dvd_zero _, ?_⟩
  have e : ℓ 1 - ((0 : ℤ) : R11) * L = 0 := by
    simp only [ℓ, sub_self, Λ_zero, Int.cast_zero, zero_mul]
  rw [e]
  exact dvd_zero _

theorem LogIs.pow {w L : R11} (h : LogIs w L) (n : ℕ) : LogIs (w ^ n) ((n : ℤ) * L) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LogIs.one L
  | succ n ih =>
    have h1 := ih.mul h
    have e : (((n + 1 : ℕ) : ℤ) : R11) * L = ((n : ℤ) : R11) * L + L := by push_cast; ring
    rw [pow_succ, e]
    exact h1

/-- The cut logarithm of a 23rd power is zero modulo 23. -/
theorem logIs_pow_twentyThree {w : R11} (h : μ ∣ w - 1) : LogIs (w ^ 23) 0 := by
  obtain ⟨h1, t, ht⟩ := (LogIs.self h).pow 23
  refine ⟨h1, t + ℓ w, ?_⟩
  push_cast at ht
  generalize ℓ (w ^ 23) = A at ht ⊢
  linear_combination ht

/-! ### The ten vectors -/
''')
for a in A:
    w(f'/-- The cut logarithm of `η{str(a).translate(sub)}²²` modulo 23. -/')
    w(f'def V{a} : R11 := ⟨{", ".join(map(str, V[a]))}⟩')
w('\nset_option Elab.async false\n')
for a in A:
    w(f'theorem logIs_η{a} : LogIs (η{a} ^ 22) V{a} :=')
    w(f'  ⟨μ_dvd_pow_twentyTwo_sub_one H{a}, (twentyThree_dvd_iff _).mpr (by decide +kernel)⟩\n')

w('''/-- **The ten vectors are independent modulo 23**: the matrix of their first ten components
is invertible modulo 23, so a combination with coefficients between 0 and 22 that vanishes
modulo 23 has all its coefficients zero. -/''')
w(wrap([f'{{{" ".join(f"r{a}" for a in A)} : ℕ}}'] + [f'(h{a} : r{a} < 23)' for a in A],
       '    ', 'theorem rem_eq_zero ', ' ', ''))
w(wrap([f'(r{a} : ℤ) * V{a}' for a in A], '      ', '    (h : (23 : R11) ∣ ', ' + ', ') :'))
w(wrap([f'r{a} = 0' for a in A], '      ', '    ', ' ∧ ', ' := by'))
w(wrap([f'⟨k{c}, c{c}⟩' for c in range(D)] + ['-⟩ :='], '      ', '  obtain ⟨', ', ', '',
       ).replace(', -⟩ :=', ', -⟩ :=').replace('⟩,\n      -⟩ :=', '⟩, -⟩ :='))
w('    (twentyThree_dvd_iff _).mp h')
simps = ([f'add_x{c}' for c in range(D)] + [f'intCast_mul_x{c}' for c in range(D)] +
         [f'V{a}' for a in A])
w(wrap(simps, '    ', '  simp only [', ', ', '] at ' + ' '.join(f'c{c}' for c in range(D))))
w('  -- the columns of the inverse matrix modulo 23')
for bi, b in enumerate(A):
    w(f'  obtain ⟨m{b}, e{b}⟩ : ∃ m : ℤ, (r{b} : ℤ) = 23 * m :=')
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

/-- Twenty-three does not divide a unit. -/
theorem not_twentyThree_dvd_unit (w : R11ˣ) : ¬ (23 : R11) ∣ (w : R11) := by
  intro h
  have h1 : IsUnit (23 : R11) := isUnit_of_dvd_unit h w.isUnit
  have h2 := (isUnit_iff_Nm _).mp h1
  have h3 : Nm (23 : R11) = 952809757913927 := by decide +kernel
  omega

/-- A unit that is congruent to the whole number `m` modulo 23: `m` is prime to 23. -/
theorem not_dvd_of_unit (w : R11ˣ) {m : ℤ} (h : (23 : R11) ∣ (w : R11) - m) : ¬ (23 : ℤ) ∣ m := by
  intro hm
  have h1 := dvd_add h (twentyThree_dvd_intCast hm)
  rw [sub_add_cancel] at h1
  exact not_twentyThree_dvd_unit w h1

theorem exists_quot_rem (a : ℤ) : ∃ (q : ℤ) (r : ℕ), r < 23 ∧ a = q * 23 + r :=
  ⟨a / 23, (a % 23).toNat, by omega, by omega⟩

/-- Splitting the exponents of a word into multiples of 23 and remainders, in any commutative
group. -/''')
assert 23 ** 11 == 952809757913927
w(f'theorem word_split {{G : Type*}} [CommGroup G] (ε {gs} : G)')
w(f'    ({qs} : ℤ) ({rs} : ℕ) :')
w(wrap([f'g{a} ^ (q{a} * 23 + (r{a} : ℤ))' for a in A], '        ', '    ε * (', ' * ', ') ='))
w(wrap([f'g{a} ^ q{a}' for a in A], '          ', '      ε * (', ' * ', ') ^ 23 *'))
w(wrap([f'g{a} ^ r{a}' for a in A], '          ', '        (', ' * ', ') := by'))
w("""  simp only [zpow_add, zpow_mul, zpow_natCast, zpow_ofNat, mul_pow]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- **The lemma on the known units**: an element of `C` that is congruent to a whole number
modulo 23 is a 23rd power. (At 19 this is the whole lemma, because there every unit is known to
be in the subgroup.) -/
theorem hlog : ∀ c ∈ C, (∃ k : ℤ, (23 : R11) ∣ (c : R11) - k) → ∃ v : R11ˣ, c = v ^ 23 := by
  rintro u hC ⟨k, hk⟩""")
w(f'  obtain ⟨ε, {", ".join(f"a{a}" for a in A)}, hε, hu⟩ := (mem_C_iff u).mp hC')
for a in A:
    w(f'  obtain ⟨q{a}, r{a}, hr{a}, rfl⟩ := exists_quot_rem a{a}')
w('  -- `u = ε · z²³ · η₂^r₂ ⋯ η₁₁^r₁₁`')
w('  obtain ⟨z, hz⟩ : ∃ z : R11ˣ,')
w(wrap([f'H{a} ^ r{a}' for a in A], '        ', '      u = ε * z ^ 23 * (', ' * ', ') :='))
w(wrap([f'H{a} ^ q{a}' for a in A], '      ', '    ⟨', ' * ', ','))
w('      by rw [hu, word_split]⟩')
w('  have hval : (u : R11) = (ε : R11) * (z : R11) ^ 23 *')
w(wrap([f'η{a} ^ r{a}' for a in A], '        ', '      (', ' * ', ') := by'))
w('    rw [hz]')
w(wrap(['Units.val_mul', 'Units.val_pow_eq_pow_val'] + [f'val_H{a}' for a in A], '      ',
       '    simp only [', ', ', ']'))
w('  -- `u²² = (z²²)²³ · Π (η_a²²)^r_a` (the sign disappears)')
w('  have hpow : (u : R11) ^ 22 = ((z : R11) ^ 22) ^ 23 *')
w(wrap([f'(η{a} ^ 22) ^ r{a}' for a in A], '        ', '      (', ' * ', ') := by'))
w("""    rw [hval]
    rcases hε with rfl | rfl
    · rw [Units.val_one]
      ring
    · rw [Units.val_neg, Units.val_one]
      ring
  -- the cut logarithm of `u²²`, computed from the factors""")
w(wrap([f'(r{a} : ℤ) * V{a}' for a in A], '      ', '  have L : LogIs ((u : R11) ^ 22) (', ' + ',
       ') := by'))
w('    rw [hpow]')
w('    exact (logIs_pow_twentyThree (μ_dvd_pow_twentyTwo_sub_one z)).mul_of_zero_left')
parts = (['(' * D + 'logIs_η2.pow r2).mul'] +
         [f'(logIs_η{a}.pow r{a})).mul' for a in A[1:-1]] + [f'(logIs_η{A[-1]}.pow r{A[-1]}))'])
w(wrap(parts, '        ', '      ', ' ', ''))
w("""  -- and computed from `u ≡ k` modulo 23
  have hk23 : ¬ (23 : ℤ) ∣ k := not_dvd_of_unit u hk
  have h1 : (23 : R11) ∣ (u : R11) ^ 22 - (k : R11) ^ 22 := hk.trans (sub_dvd_pow_sub_pow _ _ 22)
  have h2 : (23 : R11) ∣ (k : R11) ^ 22 - 1 := by
    have := twentyThree_dvd_intCast (pow_twentyTwo_sub_one hk23)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h3 : (23 : R11) ∣ (u : R11) ^ 22 - 1 := by
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  have h4 : (23 : R11) ∣ ℓ ((u : R11) ^ 22) := Λ_dvd h3
  have h5 := (dvd_sub_right h4).mp L.2
  -- so the remainders vanish""")
w(f'  obtain ⟨{", ".join(["rfl"] * D)}⟩ :=')
w(f'    rem_eq_zero {" ".join(f"hr{a}" for a in A)} h5')
w("""  have hε23 : ε ^ 23 = ε := by
    rcases hε with rfl | rfl
    · rw [one_pow]
    · exact Odd.neg_one_pow (by decide)
  refine ⟨ε * z, ?_⟩
  rw [hz]
  simp only [pow_zero, mul_one]
  rw [mul_pow, hε23]

/-! ### The lemma on units -/

/-- **The lemma on units**: a unit that is congruent to a whole number modulo 23 is a
23rd power. From the lemma on `C` (`hlog`) and the three facts of `Units.lean`: every unit has a
power in `C` (`htors`), `C` is saturated at 23 (`hsat`), and `1` is the only 23rd root of `1`
(`hroot`). -/
theorem kummer (u : R11ˣ) (h : ∃ k : ℤ, (23 : R11) ∣ (u : R11) - k) : ∃ v : R11ˣ, u = v ^ 23 :=
  Fermat.Kummer.Saturation.kummer_of_saturated (p := 23) (by norm_num) C htors hsat hlog hroot
    u h

end Fermat.TwentyThree.Eleven

#print axioms Fermat.TwentyThree.Eleven.hlog
#print axioms Fermat.TwentyThree.Eleven.kummer""")

text = '\n'.join(o) + '\n'
bad = [(n + 1, len(l)) for n, l in enumerate(text.split('\n')) if len(l) > 100]
assert not bad, bad
with open(OUT, 'w', encoding='utf-8') as f:
    f.write(text)
print('written', OUT, len(text.split('\n')) - 1, 'lines')
