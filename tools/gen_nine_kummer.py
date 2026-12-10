#!/usr/bin/env python3
"""Writes Fermat/Nineteen/Nine/Kummer.lean (the numbers are recomputed and checked here)."""
import sys
from fractions import Fraction
from math import lcm

P = 19
N = 9          # components
D = N - 1      # degree of the cut
E = P - 1      # 18
OUT = sys.argv[1]

# --- the cut logarithm -------------------------------------------------------------------
M = lcm(*range(1, D + 1))
assert M == 840
LC = [(-1) ** (k + 1) * M // k for k in range(1, D + 1)]
assert LC == [840, -420, 280, -210, 168, -140, 120, -105]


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
assert len(terms) == 36 and all(i + j >= N for (i, j), _ in terms)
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
V = {2: [11, 5, 8, 17, 12, 0, 1, 4, 18], 3: [15, 0, 4, 3, 4, 18, 11, 17, 4],
     4: [10, 16, 13, 6, 10, 12, 1, 5, 3], 5: [6, 13, 9, 7, 18, 14, 16, 9, 3],
     6: [15, 1, 8, 2, 15, 4, 0, 15, 16], 7: [8, 1, 9, 6, 14, 15, 5, 4, 14],
     8: [14, 15, 5, 11, 18, 10, 13, 5, 4], 9: [14, 11, 2, 7, 0, 18, 15, 1, 8]}
INV = [[9, 15, 16, 0, 18, 1, 4, 0], [3, 0, 6, 1, 14, 0, 1, 0], [3, 16, 0, 0, 18, 15, 10, 1],
       [3, 6, 0, 15, 15, 0, 4, 0], [4, 0, 0, 0, 5, 16, 4, 15], [3, 0, 1, 16, 18, 6, 4, 0],
       [18, 0, 0, 6, 18, 0, 5, 16], [3, 1, 15, 0, 18, 0, 4, 6]]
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

w('''import Fermat.Nineteen.Nine.Units

/-!
# The lemma on units for the numbers with nine components

The numbers are the nine-tuples of integers of `Fermat/Nineteen/Nine/Basic.lean`. Everything in
this file is built from whole numbers only: `ℤ`, `ℕ`, the nine-tuples, and the group of
nine-tuples that have an inverse. No real numbers, no number fields, no polynomials.

It is the companion, for the exponent 19, of `Fermat/Seventeen/Eight/Kummer.lean` (eight
components, exponent 17) and of `Fermat/Thirteen/Six/Kummer.lean` (six components, exponent 13),
and follows them step by step with the same names.

## What is proved

**`kummer` (the lemma on units): a unit that is congruent to a whole number modulo 19 is a
nineteenth power.**

This is classical: it is Kummer's lemma for the regular prime 19, usually proved with `p`-adic
logarithms or with Bernoulli numbers. The proof here is the classical one with a logarithm, with
the series of the logarithm cut after the eighth term and multiplied by 840, so that only whole
numbers appear.

## How

**The number `μ`.** `μ = 2 − t₁` has norm 19, and `μ⁹ = 19·κ` for a nine-tuple `κ`
(`μ_pow_nine`, in `Basic.lean`): modulo 19, a multiple of `μ⁹` is zero. Every number is
congruent to a whole number modulo `μ` (`μ_dvd_sub`, in `Basic.lean`: each `t_k − 2` is a
multiple of `μ`), and for a unit that whole number is prime to 19, so its eighteenth power is `1`
modulo 19 (Fermat's little theorem, `pow_eighteen_sub_one`): **`w¹⁸ ≡ 1` modulo `μ` for every
unit `w`** (`μ_dvd_pow_eighteen_sub_one`).

**The cut logarithm.**
`Λ x = 840x − 420x² + 280x³ − 210x⁴ + 168x⁵ − 140x⁶ + 120x⁷ − 105x⁸`. Every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 9 (`Λ_add`, an identity that holds in
any commutative ring). So if `μ` divides `x` and `y`, the difference is a multiple of `μ⁹`, hence
of 19 (`Λ_add_dvd`). With `ℓ w = Λ(w − 1)` this says: **on the numbers congruent to `1` modulo
`μ`, `ℓ` turns products into sums, modulo 19** (`ℓ_mul`, and `LogIs.mul`, `LogIs.pow` for the
bookkeeping). In particular `ℓ(w¹⁹) ≡ 0`, and `ℓ(w) ≡ 0` when `w ≡ 1` modulo 19 (`Λ_dvd`).

**The eight vectors.** For the eight units `η₂, …, η₉` of `Units.lean`, `ℓ(η_a¹⁸)` is computed
modulo 19 (`logIs_η2` … `logIs_η9`): the eight nine-tuples `V₂, …, V₉`. They are independent
modulo 19: whole numbers `r₂, …, r₉` between 0 and 18 with `Σ r_a·V_a ≡ 0` are all zero
(`rem_eq_zero`).

**The lemma on units.** By `unit_eq`, `u = ± z¹⁹ · η₂^r₂ ⋯ η₉^r₉` with `0 ≤ r_a < 19`. Then
`u¹⁸ = (z¹⁸)¹⁹ · Π (η_a¹⁸)^r_a`, all factors congruent to 1 modulo `μ`, so
`ℓ(u¹⁸) ≡ Σ r_a·V_a` modulo 19. On the other hand `u ≡ k` modulo 19 with `k` prime to 19, so
`u¹⁸ ≡ k¹⁸ ≡ 1` modulo 19 and `ℓ(u¹⁸) ≡ 0`. Hence every `r_a` is zero and `u = ± z¹⁹ = (± z)¹⁹`.

The polynomial of `Λ_add`, the vectors `V_a` and the inverse modulo 19 of the matrix of their
first eight components are printed by `experiments/path_x_log.py 19` (computed outside Lean;
every use of them is checked here).
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Nineteen.Nine

/-! ### The number `μ` -/

/-- `μ` divides 19 (19 is `μ⁹` times a unit). -/
theorem μ_dvd_nineteen : μ ∣ (19 : R9) := by
  have h := (μ_dvd_intCast 19).mpr (dvd_refl 19)
  rwa [Int.cast_ofNat] at h

/-- **Fermat's little theorem for 19**, by the eighteen cases. -/
theorem pow_eighteen_sub_one {c : ℤ} (h : ¬ (19 : ℤ) ∣ c) : (19 : ℤ) ∣ c ^ 18 - 1 := by
  have h0 : (19 : ℤ) ∣ c - c % 19 := ⟨c / 19, by omega⟩
  have h1 : (19 : ℤ) ∣ c ^ 18 - (c % 19) ^ 18 := h0.trans (sub_dvd_pow_sub_pow c (c % 19) 18)''')
w(wrap([f'c % 19 = {i}' for i in range(1, P)], '      ', '  have h2 : ', ' ∨ ', ' := by'))
w('''    omega
  have h3 : (19 : ℤ) ∣ (c % 19) ^ 18 - 1 := by''')
w(wrap(['h'] * E, '      ', '    rcases h2 with ', ' | ', ' <;>'))
w('''      rw [h] <;> decide +kernel
  have h4 := dvd_add h1 h3
  rwa [sub_add_sub_cancel] at h4

/-- A whole number divisible by 19 is divisible by 19 as a nine-tuple. -/
theorem nineteen_dvd_intCast {n : ℤ} (h : (19 : ℤ) ∣ n) : (19 : R9) ∣ (n : R9) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨(q : R9), by push_cast; ring⟩

/-- **The eighteenth power of a unit is congruent to 1 modulo `μ`.** -/
theorem μ_dvd_pow_eighteen_sub_one (w : R9ˣ) : μ ∣ (w : R9) ^ 18 - 1 := by
  have hc := μ_dvd_sub (w : R9)
  generalize 2 * sumc (w : R9) = c at hc
  have h19 : ¬ (19 : ℤ) ∣ c := by
    intro h
    have h1 : μ ∣ (c : R9) := (μ_dvd_intCast c).mpr h
    have h2 : μ ∣ (w : R9) := by
      have := dvd_add hc h1
      rwa [sub_add_cancel] at this
    have h3 := Nm_dvd h2
    rw [Nm_μ] at h3
    rcases (isUnit_iff_Nm _).mp w.isUnit with h4 | h4 <;> rw [h4] at h3 <;> omega
  have h5 : μ ∣ (c : R9) ^ 18 - 1 := by
    have := (μ_dvd_intCast _).mpr (pow_eighteen_sub_one h19)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h6 : μ ∣ (w : R9) ^ 18 - (c : R9) ^ 18 := hc.trans (sub_dvd_pow_sub_pow _ _ 18)
  have h7 := dvd_add h6 h5
  rwa [sub_add_sub_cancel] at h7

/-! ### The cut logarithm -/

/-- 840 times the series of `log (1 + x)`, cut after the eighth term. -/
def Λ (x : R9) : R9 :=''')
w(wrap(lam_def, '    ', '  ', ' ', ''))
w('''
/-- **The cut logarithm is additive up to terms of degree nine**: every term of
`Λ(x + y + xy) − Λ(x) − Λ(y)` has total degree at least 9. (An identity between polynomials in
`x` and `y` with whole coefficients; it holds in any commutative ring.) -/
theorem Λ_add (x y : R9) :
    Λ (x + y + x * y) - Λ x - Λ y =''')
w(wrap(t_xy, '        ', '      -(', ' + ', ') := by'))
w('''  simp only [Λ]
  ring

theorem Λ_zero : Λ 0 = 0 := by decide +kernel

/-- For multiples of `μ` the cut logarithm is additive modulo 19: every term of the difference
is a multiple of `μ⁹ = 19·κ`. -/
theorem Λ_add_dvd {x y : R9} (hx : μ ∣ x) (hy : μ ∣ y) :
    (19 : R9) ∣ Λ (x + y + x * y) - Λ x - Λ y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy''')
w(wrap(t_ab, '    ', '  refine ⟨κ * -(', ' + ', '), ?_⟩'))
w('  rw [Λ_add]')
w(wrap(t_ab, '    ', '  linear_combination (-(', ' + ', ')) *'))
w('''    μ_pow_nine

/-- The cut logarithm of a multiple of 19 is a multiple of 19. -/
theorem Λ_dvd {x : R9} (h : (19 : R9) ∣ x) : (19 : R9) ∣ Λ x := by
  obtain ⟨t, rfl⟩ := h''')
w(wrap(lam_dvd, '    ', '  refine ⟨', ' ', ', ?_⟩'))
w('''  simp only [Λ]
  ring

/-- The cut logarithm of `w`, for `w` congruent to 1 modulo `μ`. -/
def ℓ (w : R9) : R9 := Λ (w - 1)

/-- The numbers congruent to 1 modulo `μ` are closed under products. -/
theorem one_mod_mul {w w' : R9} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) : μ ∣ w * w' - 1 := by
  have e : w * w' - 1 = (w - 1) * w' + (w' - 1) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right h w') h'

/-- **On the numbers congruent to 1 modulo `μ`, the cut logarithm turns products into sums,
modulo 19.** -/
theorem ℓ_mul {w w' : R9} (h : μ ∣ w - 1) (h' : μ ∣ w' - 1) :
    (19 : R9) ∣ ℓ (w * w') - (ℓ w + ℓ w') := by
  have e : w * w' - 1 = (w - 1) + (w' - 1) + (w - 1) * (w' - 1) := by ring
  have h1 := Λ_add_dvd h h'
  rw [sub_sub] at h1
  simp only [ℓ]
  rw [e]
  exact h1

/-- `w` is congruent to 1 modulo `μ`, and its cut logarithm is congruent to `L` modulo 19. -/
def LogIs (w L : R9) : Prop := μ ∣ w - 1 ∧ (19 : R9) ∣ ℓ w - L

theorem LogIs.self {w : R9} (h : μ ∣ w - 1) : LogIs w (ℓ w) :=
  ⟨h, by rw [sub_self]; exact dvd_zero _⟩

theorem LogIs.mul {w w' L L' : R9} (h : LogIs w L) (h' : LogIs w' L') :
    LogIs (w * w') (L + L') := by
  obtain ⟨h1, t, ht⟩ := h
  obtain ⟨h1', t', ht'⟩ := h'
  obtain ⟨s, hs⟩ := ℓ_mul h1 h1'
  refine ⟨one_mod_mul h1 h1', t + t' + s, ?_⟩
  generalize ℓ (w * w') = A at hs ⊢
  linear_combination ht + ht' + hs

theorem LogIs.mul_of_zero_left {w w' L' : R9} (h : LogIs w 0) (h' : LogIs w' L') :
    LogIs (w * w') L' := by
  have h1 := h.mul h'
  rwa [zero_add] at h1

theorem LogIs.one (L : R9) : LogIs 1 ((0 : ℤ) * L) := by
  refine ⟨by rw [sub_self]; exact dvd_zero _, ?_⟩
  have e : ℓ 1 - ((0 : ℤ) : R9) * L = 0 := by
    simp only [ℓ, sub_self, Λ_zero, Int.cast_zero, zero_mul]
  rw [e]
  exact dvd_zero _

theorem LogIs.pow {w L : R9} (h : LogIs w L) (n : ℕ) : LogIs (w ^ n) ((n : ℤ) * L) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LogIs.one L
  | succ n ih =>
    have h1 := ih.mul h
    have e : (((n + 1 : ℕ) : ℤ) : R9) * L = ((n : ℤ) : R9) * L + L := by push_cast; ring
    rw [pow_succ, e]
    exact h1

/-- The cut logarithm of a nineteenth power is zero modulo 19. -/
theorem logIs_pow_nineteen {w : R9} (h : μ ∣ w - 1) : LogIs (w ^ 19) 0 := by
  obtain ⟨h1, t, ht⟩ := (LogIs.self h).pow 19
  refine ⟨h1, t + ℓ w, ?_⟩
  push_cast at ht
  generalize ℓ (w ^ 19) = A at ht ⊢
  linear_combination ht

/-! ### The eight vectors -/
''')
for a in A:
    w(f'/-- The cut logarithm of `η{str(a).translate(sub)}¹⁸` modulo 19. -/')
    w(f'def V{a} : R9 := ⟨{", ".join(map(str, V[a]))}⟩')
w('\nset_option Elab.async false\n')
for a in A:
    w(f'theorem logIs_η{a} : LogIs (η{a} ^ 18) V{a} :=')
    w(f'  ⟨μ_dvd_pow_eighteen_sub_one H{a}, (nineteen_dvd_iff _).mpr (by decide +kernel)⟩\n')

w('''/-- **The eight vectors are independent modulo 19**: the matrix of their first eight components
is invertible modulo 19, so a combination with coefficients between 0 and 18 that vanishes
modulo 19 has all its coefficients zero. -/''')
w(wrap([f'{{{" ".join(f"r{a}" for a in A)} : ℕ}}'] + [f'(h{a} : r{a} < 19)' for a in A],
       '    ', 'theorem rem_eq_zero ', ' ', ''))
w(wrap([f'(r{a} : ℤ) * V{a}' for a in A], '      ', '    (h : (19 : R9) ∣ ', ' + ', ') :'))
w(wrap([f'r{a} = 0' for a in A], '      ', '    ', ' ∧ ', ' := by'))
w(wrap([f'⟨k{c}, c{c}⟩' for c in range(D)] + ['-⟩ :='], '      ', '  obtain ⟨', ', ', '',
       ).replace(', -⟩ :=', ', -⟩ :=').replace('⟩,\n      -⟩ :=', '⟩, -⟩ :='))
w('    (nineteen_dvd_iff _).mp h')
simps = ([f'add_x{c}' for c in range(D)] + [f'intCast_mul_x{c}' for c in range(D)] +
         [f'V{a}' for a in A])
w(wrap(simps, '    ', '  simp only [', ', ', '] at ' + ' '.join(f'c{c}' for c in range(D))))
w('  -- the columns of the inverse matrix modulo 19')
for bi, b in enumerate(A):
    w(f'  obtain ⟨m{b}, e{b}⟩ : ∃ m : ℤ, (r{b} : ℤ) = 19 * m :=')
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
/-! ### The lemma on units -/

/-- Nineteen does not divide a unit. -/
theorem not_nineteen_dvd_unit (w : R9ˣ) : ¬ (19 : R9) ∣ (w : R9) := by
  intro h
  have h1 : IsUnit (19 : R9) := isUnit_of_dvd_unit h w.isUnit
  have h2 := (isUnit_iff_Nm _).mp h1
  have h3 : Nm (19 : R9) = 322687697779 := by decide +kernel
  omega

/-- A unit that is congruent to the whole number `m` modulo 19: `m` is prime to 19. -/
theorem not_dvd_of_unit (w : R9ˣ) {m : ℤ} (h : (19 : R9) ∣ (w : R9) - m) : ¬ (19 : ℤ) ∣ m := by
  intro hm
  have h1 := dvd_add h (nineteen_dvd_intCast hm)
  rw [sub_add_cancel] at h1
  exact not_nineteen_dvd_unit w h1

theorem exists_quot_rem (a : ℤ) : ∃ (q : ℤ) (r : ℕ), r < 19 ∧ a = q * 19 + r :=
  ⟨a / 19, (a % 19).toNat, by omega, by omega⟩

/-- Splitting the exponents of a word into multiples of 19 and remainders, in any commutative
group. -/''')
assert 19 ** 9 == 322687697779
w(f'theorem word_split {{G : Type*}} [CommGroup G] (ε {gs} : G)')
w(f'    ({qs} : ℤ) ({rs} : ℕ) :')
w(wrap([f'g{a} ^ (q{a} * 19 + (r{a} : ℤ))' for a in A], '        ', '    ε * ', ' * ', ' ='))
w(wrap([f'g{a} ^ q{a}' for a in A], '          ', '      ε * (', ' * ', ') ^ 19 *'))
w(wrap([f'g{a} ^ r{a}' for a in A], '          ', '        (', ' * ', ') := by'))
w('''  simp only [zpow_add, zpow_mul, zpow_natCast, zpow_ofNat, mul_pow]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- **The lemma on units**: a unit that is congruent to a whole number modulo 19 is a
nineteenth power. -/
theorem kummer (u : R9ˣ) (h : ∃ k : ℤ, (19 : R9) ∣ (u : R9) - k) : ∃ v : R9ˣ, u = v ^ 19 := by
  obtain ⟨k, hk⟩ := h''')
w(f'  obtain ⟨ε, {", ".join(f"a{a}" for a in A)}, hε, hu⟩ := unit_eq u')
for a in A:
    w(f'  obtain ⟨q{a}, r{a}, hr{a}, rfl⟩ := exists_quot_rem a{a}')
w('  -- `u = ε · z¹⁹ · η₂^r₂ ⋯ η₉^r₉`')
w('  obtain ⟨z, hz⟩ : ∃ z : R9ˣ,')
w(wrap([f'H{a} ^ r{a}' for a in A], '        ', '      u = ε * z ^ 19 * (', ' * ', ') :='))
w(wrap([f'H{a} ^ q{a}' for a in A], '      ', '    ⟨', ' * ', ','))
w('      by rw [hu, word_split]⟩')
w('  have hval : (u : R9) = (ε : R9) * (z : R9) ^ 19 *')
w(wrap([f'η{a} ^ r{a}' for a in A], '        ', '      (', ' * ', ') := by'))
w('    rw [hz]')
w(wrap(['Units.val_mul', 'Units.val_pow_eq_pow_val'] + [f'val_H{a}' for a in A], '      ',
       '    simp only [', ', ', ']'))
w('  -- `u¹⁸ = (z¹⁸)¹⁹ · Π (η_a¹⁸)^r_a` (the sign disappears)')
w('  have hpow : (u : R9) ^ 18 = ((z : R9) ^ 18) ^ 19 *')
w(wrap([f'(η{a} ^ 18) ^ r{a}' for a in A], '        ', '      (', ' * ', ') := by'))
w('''    rw [hval]
    rcases hε with rfl | rfl
    · rw [Units.val_one]
      ring
    · rw [Units.val_neg, Units.val_one]
      ring
  -- the cut logarithm of `u¹⁸`, computed from the factors''')
w(wrap([f'(r{a} : ℤ) * V{a}' for a in A], '      ', '  have L : LogIs ((u : R9) ^ 18) (', ' + ',
       ') := by'))
w('    rw [hpow]')
w('    exact (logIs_pow_nineteen (μ_dvd_pow_eighteen_sub_one z)).mul_of_zero_left')
parts = (['(' * D + 'logIs_η2.pow r2).mul'] +
         [f'(logIs_η{a}.pow r{a})).mul' for a in A[1:-1]] + [f'(logIs_η{A[-1]}.pow r{A[-1]}))'])
w(wrap(parts, '        ', '      ', ' ', ''))
w('''  -- and computed from `u ≡ k` modulo 19
  have hk19 : ¬ (19 : ℤ) ∣ k := not_dvd_of_unit u hk
  have h1 : (19 : R9) ∣ (u : R9) ^ 18 - (k : R9) ^ 18 := hk.trans (sub_dvd_pow_sub_pow _ _ 18)
  have h2 : (19 : R9) ∣ (k : R9) ^ 18 - 1 := by
    have := nineteen_dvd_intCast (pow_eighteen_sub_one hk19)
    rwa [Int.cast_sub, Int.cast_pow, Int.cast_one] at this
  have h3 : (19 : R9) ∣ (u : R9) ^ 18 - 1 := by
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  have h4 : (19 : R9) ∣ ℓ ((u : R9) ^ 18) := Λ_dvd h3
  have h5 := (dvd_sub_right h4).mp L.2
  -- so the remainders vanish''')
w(f'  obtain ⟨{", ".join(["rfl"] * D)}⟩ :=')
w(f'    rem_eq_zero {" ".join(f"hr{a}" for a in A)} h5')
w('''  have hε19 : ε ^ 19 = ε := by
    rcases hε with rfl | rfl
    · rw [one_pow]
    · exact Odd.neg_one_pow (by decide)
  refine ⟨ε * z, ?_⟩
  rw [hz]
  simp only [pow_zero, mul_one]
  rw [mul_pow, hε19]

end Fermat.Nineteen.Nine

#print axioms Fermat.Nineteen.Nine.kummer''')

text = '\n'.join(o) + '\n'
bad = [(n + 1, len(l)) for n, l in enumerate(text.split('\n')) if len(l) > 100]
assert not bad, bad
open(OUT, 'w', encoding='utf-8').write(text)
print('written', OUT, len(text.split('\n')) - 1, 'lines')
