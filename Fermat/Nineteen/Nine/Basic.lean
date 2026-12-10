import Fermat.Kummer.AmGmNine
import Fermat.Kummer.Conjugations
import Fermat.Nineteen.Nine.Core

/-!
# Numbers with nine whole-number components (the real numbers at 19)

A number of this file is nine integers `(x0, x1, …, x8)`, read as

    x0·t₁ + x1·t₂ + x2·t₄ + x3·t₈ + x4·t₃ + x5·t₆ + x6·t₇ + x7·t₅ + x8·t₉,

where `t_k = ζ^k + ζ^(−k)` for a 19th root of unity `ζ`. Neither `ζ` nor any real or complex
number appears below: a number *is* the nonuple, and the only thing taken from that reading is
the rule for multiplying two nonuples. Everything here is built from whole numbers only: `ℤ`,
`ℕ` and the structure `R9`. No real numbers, no number fields, no polynomials.

It is the companion, for the exponent 19, of `Fermat/Seventeen/Eight/Basic.lean` (eight
components, exponent 17) and of `Fermat/Thirteen/Six/Basic.lean` (six components, exponent 13),
and follows the first section by section with the same names.

## The order of the nine basis numbers

The basis is ordered so that each basis number is the previous one with its index doubled
modulo 19, up to sign (`1 → 2 → 4 → 8 → 16 = −3`, `3 → 6 → 12 = −7`, `7 → 14 = −5`,
`5 → 10 = −9`, `9 → 18 = −1`):

    e0 = t₁,  e1 = t₂,  e2 = t₄,  e3 = t₈,  e4 = t₃,  e5 = t₆,  e6 = t₇,  e7 = t₅,  e8 = t₉.

Then the conjugation `ζ ↦ ζ²` is the cyclic shift
`sh (x0, …, x8) = (x8, x0, x1, x2, x3, x4, x5, x6, x7)`.

## The rule of multiplication

It comes from `t_i·t_j = t_(i+j) + t_(i−j)`, with `t_k = t_(−k) = t_(19−k)`, `t₀ = 2` and
`t₁ + … + t₉ = −1`. So `2 = −2(t₁ + … + t₉)`: **the number one is the nonuple of nine `−1`**,
and the whole number `n` is `(−n, …, −n)`. The nine formulas of the product are written by
`tools/gen_real_core.py 19` into `Fermat/Nineteen/Nine/Core.lean` (which imports nothing, so
that files of kernel computations can be checked without loading Mathlib), and the whole table
is checked inside Lean by `tk_mul` below.

Component 0 of `x·y` is `−2(x0y0 + x1y1 + x2y2 + x3y3 + x4y4 + x5y5 + x6y6 + x7y7) − x8y8` plus
the eight symmetric pairs `(0,1), (1,4), (2,4), (2,7), (3,6), (3,8), (5,6), (5,7)`; the other
components are the same formula with all indices shifted (the conjugation is a shift).

## What is in this file

* The arithmetic of `R9`, with a `CommRing` instance in which every axiom is an identity between
  integer polynomials (`ring` on each of the nine components).
* The conjugation `sh`, a ring homomorphism with `sh⁹ = id` (`sh_nine`); its underlying
  function is `shf` of `Core.lean` (`sh_eq_shf`).
* The form `T x = 19·(x0² + … + x8²) − 2·(x0 + … + x8)²` (`T_eq`). It is never negative,
  vanishes only at zero, and is "the trace of the square": the nine conjugates of `x²` add up to
  `T x` (`tr_sq`).
* The norm `Nm x`, **defined without writing down a form of degree nine**: the product
  `prodConj x` of the nine conjugates of `x` is fixed by the shift, so its nine components are
  equal, and `Nm x` is minus the first of them: `prodConj x = Nm x` (`prodConj_eq_Nm`). The norm
  is multiplicative (`Nm_mul`). **The degree is odd**, and that is the one place where this file
  differs in substance from the files for six and eight components: `Nm (−x) = −Nm x`
  (`Nm_neg`), the norm of the whole number `n` is `n⁹` (`Nm_intCast`), and the nine basis
  numbers have norm `−1`, not `1` (`Nm_e0`, …, `Nm_e8`). The norm is also the function `nmf` of
  `Core.lean`, which takes the product in two steps of three (`Nm_eq_nmf`).
* `Nm x = 0` only for `x = 0` (`Nm_eq_zero_iff`), by descent through the prime above 19, as for
  eight components. The number `μ = 2 − t₁` has norm 19 (`Nm_μ`), its ninth power is 19 times a
  unit (`μ_pow_nine`), and `μ` divides a number exactly when 19 divides the sum of its
  components (`μ_dvd_iff`). The sum of the components of a product is twice the product of the
  sums, modulo 19 (`sumc_mul`); so a number of norm zero has a sum of components divisible by
  19, is divisible by `μ`, and the quotient again has norm zero. Nine steps give a divisor 19,
  and dividing by 19 divides the trace form by `19²`. Hence no zero divisors.
* Units are the numbers of norm `±1` (`isUnit_iff_Nm`); a whole number divides a nonuple
  exactly when it divides the nine components (`intCast_dvd_iff`).
* The nine conjugations as a `Fermat.Kummer.Conjugations R9 9` (`conj9`).
* **The inequality of the means** `9⁹·Nm² ≤ T⁹` (`amgm`): the nine conjugates of `x²` are
  squares, so by `Fermat.Kummer.isSumSq_amgm_nine` twice `(their sum)⁹ − 9⁹·(their product)` is
  a sum of squares; it is twice the whole number `T⁹ − 9⁹Nm²`, and a whole number that is a sum
  of squares is `≥ 0` (`Fermat.Kummer.Conjugations.intCast_nonneg_of_isSumSq`).

All of this is classical: in the usual language these are the integers of the real subfield of
the field of 19th roots of unity (the cyclic field of degree nine and conductor 19), with its
norm and its trace form; that 19 is the ninth power of a prime of norm 19 there, up to a unit,
is the usual statement that 19 is totally ramified.

## A note for proofs that use this file

Do not ask Lean to see by computation (`rfl`, or `exact` up to unfolding) that two products of
several numbers are equal when they are not written the same way: it then unfolds the rule of
multiplication, and for a product of nine factors (such as `prodConj`) it does not finish.
Rewrite to the same written form with `rw` or `simp only` (as in `conj9` below), or use `ring`
in `R9` with the factors as atoms; `r9` (components, then `ring`) is for identities with few
multiplications, and `decide +kernel` for identities between closed numbers.

A definition whose value is a product of six or more numbers needs
`set_option maxRecDepth 8000 in` in front of it (see `prodConj`); otherwise `rw` and `simp only`
with the name of the definition fail with "maximum recursion depth has been reached".

Because the degree is odd, the sign of a number is seen by its norm: do not copy from the files
for six and eight components a step that replaces `Nm (−x)` by `Nm x`.
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Nineteen.Nine

@[simp] theorem zero_x0 : (0 : R9).x0 = 0 := rfl
@[simp] theorem zero_x1 : (0 : R9).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : R9).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : R9).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : R9).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : R9).x5 = 0 := rfl
@[simp] theorem zero_x6 : (0 : R9).x6 = 0 := rfl
@[simp] theorem zero_x7 : (0 : R9).x7 = 0 := rfl
@[simp] theorem zero_x8 : (0 : R9).x8 = 0 := rfl
@[simp] theorem one_x0 : (1 : R9).x0 = -1 := rfl
@[simp] theorem one_x1 : (1 : R9).x1 = -1 := rfl
@[simp] theorem one_x2 : (1 : R9).x2 = -1 := rfl
@[simp] theorem one_x3 : (1 : R9).x3 = -1 := rfl
@[simp] theorem one_x4 : (1 : R9).x4 = -1 := rfl
@[simp] theorem one_x5 : (1 : R9).x5 = -1 := rfl
@[simp] theorem one_x6 : (1 : R9).x6 = -1 := rfl
@[simp] theorem one_x7 : (1 : R9).x7 = -1 := rfl
@[simp] theorem one_x8 : (1 : R9).x8 = -1 := rfl
@[simp] theorem add_x0 (x y : R9) : (x + y).x0 = x.x0 + y.x0 := rfl
@[simp] theorem add_x1 (x y : R9) : (x + y).x1 = x.x1 + y.x1 := rfl
@[simp] theorem add_x2 (x y : R9) : (x + y).x2 = x.x2 + y.x2 := rfl
@[simp] theorem add_x3 (x y : R9) : (x + y).x3 = x.x3 + y.x3 := rfl
@[simp] theorem add_x4 (x y : R9) : (x + y).x4 = x.x4 + y.x4 := rfl
@[simp] theorem add_x5 (x y : R9) : (x + y).x5 = x.x5 + y.x5 := rfl
@[simp] theorem add_x6 (x y : R9) : (x + y).x6 = x.x6 + y.x6 := rfl
@[simp] theorem add_x7 (x y : R9) : (x + y).x7 = x.x7 + y.x7 := rfl
@[simp] theorem add_x8 (x y : R9) : (x + y).x8 = x.x8 + y.x8 := rfl
@[simp] theorem neg_x0 (x : R9) : (-x).x0 = -x.x0 := rfl
@[simp] theorem neg_x1 (x : R9) : (-x).x1 = -x.x1 := rfl
@[simp] theorem neg_x2 (x : R9) : (-x).x2 = -x.x2 := rfl
@[simp] theorem neg_x3 (x : R9) : (-x).x3 = -x.x3 := rfl
@[simp] theorem neg_x4 (x : R9) : (-x).x4 = -x.x4 := rfl
@[simp] theorem neg_x5 (x : R9) : (-x).x5 = -x.x5 := rfl
@[simp] theorem neg_x6 (x : R9) : (-x).x6 = -x.x6 := rfl
@[simp] theorem neg_x7 (x : R9) : (-x).x7 = -x.x7 := rfl
@[simp] theorem neg_x8 (x : R9) : (-x).x8 = -x.x8 := rfl
@[simp] theorem sub_x0 (x y : R9) : (x - y).x0 = x.x0 - y.x0 := rfl
@[simp] theorem sub_x1 (x y : R9) : (x - y).x1 = x.x1 - y.x1 := rfl
@[simp] theorem sub_x2 (x y : R9) : (x - y).x2 = x.x2 - y.x2 := rfl
@[simp] theorem sub_x3 (x y : R9) : (x - y).x3 = x.x3 - y.x3 := rfl
@[simp] theorem sub_x4 (x y : R9) : (x - y).x4 = x.x4 - y.x4 := rfl
@[simp] theorem sub_x5 (x y : R9) : (x - y).x5 = x.x5 - y.x5 := rfl
@[simp] theorem sub_x6 (x y : R9) : (x - y).x6 = x.x6 - y.x6 := rfl
@[simp] theorem sub_x7 (x y : R9) : (x - y).x7 = x.x7 - y.x7 := rfl
@[simp] theorem sub_x8 (x y : R9) : (x - y).x8 = x.x8 - y.x8 := rfl
@[simp] theorem mul_x0 (x y : R9) :
    (x * y).x0 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) - 2 * (x.x6 * y.x6) - 2 * (x.x7 * y.x7) - x.x8 * y.x8 +
      (x.x0 * y.x1 + x.x1 * y.x0) + (x.x1 * y.x4 + x.x4 * y.x1) + (x.x2 * y.x4 + x.x4 * y.x2) +
      (x.x2 * y.x7 + x.x7 * y.x2) + (x.x3 * y.x6 + x.x6 * y.x3) + (x.x3 * y.x8 + x.x8 * y.x3) +
      (x.x5 * y.x6 + x.x6 * y.x5) + (x.x5 * y.x7 + x.x7 * y.x5) := rfl
@[simp] theorem mul_x1 (x y : R9) :
    (x * y).x1 = -(x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) - 2 * (x.x6 * y.x6) - 2 * (x.x7 * y.x7) -
      2 * (x.x8 * y.x8) + (x.x0 * y.x4 + x.x4 * y.x0) + (x.x1 * y.x2 + x.x2 * y.x1) +
      (x.x2 * y.x5 + x.x5 * y.x2) + (x.x3 * y.x5 + x.x5 * y.x3) + (x.x3 * y.x8 + x.x8 * y.x3) +
      (x.x4 * y.x7 + x.x7 * y.x4) + (x.x6 * y.x7 + x.x7 * y.x6) + (x.x6 * y.x8 + x.x8 * y.x6) := rfl
@[simp] theorem mul_x2 (x y : R9) :
    (x * y).x2 = -2 * (x.x0 * y.x0) - x.x1 * y.x1 - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) - 2 * (x.x6 * y.x6) - 2 * (x.x7 * y.x7) -
      2 * (x.x8 * y.x8) + (x.x0 * y.x4 + x.x4 * y.x0) + (x.x0 * y.x7 + x.x7 * y.x0) +
      (x.x1 * y.x5 + x.x5 * y.x1) + (x.x2 * y.x3 + x.x3 * y.x2) + (x.x3 * y.x6 + x.x6 * y.x3) +
      (x.x4 * y.x6 + x.x6 * y.x4) + (x.x5 * y.x8 + x.x8 * y.x5) + (x.x7 * y.x8 + x.x8 * y.x7) := rfl
@[simp] theorem mul_x3 (x y : R9) :
    (x * y).x3 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - x.x2 * y.x2 - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) - 2 * (x.x6 * y.x6) - 2 * (x.x7 * y.x7) -
      2 * (x.x8 * y.x8) + (x.x0 * y.x6 + x.x6 * y.x0) + (x.x0 * y.x8 + x.x8 * y.x0) +
      (x.x1 * y.x5 + x.x5 * y.x1) + (x.x1 * y.x8 + x.x8 * y.x1) + (x.x2 * y.x6 + x.x6 * y.x2) +
      (x.x3 * y.x4 + x.x4 * y.x3) + (x.x4 * y.x7 + x.x7 * y.x4) + (x.x5 * y.x7 + x.x7 * y.x5) := rfl
@[simp] theorem mul_x4 (x y : R9) :
    (x * y).x4 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - x.x3 * y.x3 -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) - 2 * (x.x6 * y.x6) - 2 * (x.x7 * y.x7) -
      2 * (x.x8 * y.x8) + (x.x0 * y.x1 + x.x1 * y.x0) + (x.x0 * y.x2 + x.x2 * y.x0) +
      (x.x1 * y.x7 + x.x7 * y.x1) + (x.x2 * y.x6 + x.x6 * y.x2) + (x.x3 * y.x7 + x.x7 * y.x3) +
      (x.x4 * y.x5 + x.x5 * y.x4) + (x.x5 * y.x8 + x.x8 * y.x5) + (x.x6 * y.x8 + x.x8 * y.x6) := rfl
@[simp] theorem mul_x5 (x y : R9) :
    (x * y).x5 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      x.x4 * y.x4 - 2 * (x.x5 * y.x5) - 2 * (x.x6 * y.x6) - 2 * (x.x7 * y.x7) - 2 * (x.x8 * y.x8) +
      (x.x0 * y.x6 + x.x6 * y.x0) + (x.x0 * y.x7 + x.x7 * y.x0) + (x.x1 * y.x2 + x.x2 * y.x1) +
      (x.x1 * y.x3 + x.x3 * y.x1) + (x.x2 * y.x8 + x.x8 * y.x2) + (x.x3 * y.x7 + x.x7 * y.x3) +
      (x.x4 * y.x8 + x.x8 * y.x4) + (x.x5 * y.x6 + x.x6 * y.x5) := rfl
@[simp] theorem mul_x6 (x y : R9) :
    (x * y).x6 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - x.x5 * y.x5 - 2 * (x.x6 * y.x6) - 2 * (x.x7 * y.x7) - 2 * (x.x8 * y.x8) +
      (x.x0 * y.x3 + x.x3 * y.x0) + (x.x0 * y.x5 + x.x5 * y.x0) + (x.x1 * y.x7 + x.x7 * y.x1) +
      (x.x1 * y.x8 + x.x8 * y.x1) + (x.x2 * y.x3 + x.x3 * y.x2) + (x.x2 * y.x4 + x.x4 * y.x2) +
      (x.x4 * y.x8 + x.x8 * y.x4) + (x.x6 * y.x7 + x.x7 * y.x6) := rfl
@[simp] theorem mul_x7 (x y : R9) :
    (x * y).x7 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) - x.x6 * y.x6 - 2 * (x.x7 * y.x7) - 2 * (x.x8 * y.x8) +
      (x.x0 * y.x2 + x.x2 * y.x0) + (x.x0 * y.x5 + x.x5 * y.x0) + (x.x1 * y.x4 + x.x4 * y.x1) +
      (x.x1 * y.x6 + x.x6 * y.x1) + (x.x2 * y.x8 + x.x8 * y.x2) + (x.x3 * y.x4 + x.x4 * y.x3) +
      (x.x3 * y.x5 + x.x5 * y.x3) + (x.x7 * y.x8 + x.x8 * y.x7) := rfl
@[simp] theorem mul_x8 (x y : R9) :
    (x * y).x8 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) - 2 * (x.x6 * y.x6) - x.x7 * y.x7 - 2 * (x.x8 * y.x8) +
      (x.x0 * y.x3 + x.x3 * y.x0) + (x.x0 * y.x8 + x.x8 * y.x0) + (x.x1 * y.x3 + x.x3 * y.x1) +
      (x.x1 * y.x6 + x.x6 * y.x1) + (x.x2 * y.x5 + x.x5 * y.x2) + (x.x2 * y.x7 + x.x7 * y.x2) +
      (x.x4 * y.x5 + x.x5 * y.x4) + (x.x4 * y.x6 + x.x6 * y.x4) := rfl
@[simp] theorem natCast_x0 (n : ℕ) : (n : R9).x0 = -(n : ℤ) := rfl
@[simp] theorem natCast_x1 (n : ℕ) : (n : R9).x1 = -(n : ℤ) := rfl
@[simp] theorem natCast_x2 (n : ℕ) : (n : R9).x2 = -(n : ℤ) := rfl
@[simp] theorem natCast_x3 (n : ℕ) : (n : R9).x3 = -(n : ℤ) := rfl
@[simp] theorem natCast_x4 (n : ℕ) : (n : R9).x4 = -(n : ℤ) := rfl
@[simp] theorem natCast_x5 (n : ℕ) : (n : R9).x5 = -(n : ℤ) := rfl
@[simp] theorem natCast_x6 (n : ℕ) : (n : R9).x6 = -(n : ℤ) := rfl
@[simp] theorem natCast_x7 (n : ℕ) : (n : R9).x7 = -(n : ℤ) := rfl
@[simp] theorem natCast_x8 (n : ℕ) : (n : R9).x8 = -(n : ℤ) := rfl
@[simp] theorem intCast_x0 (n : ℤ) : (n : R9).x0 = -n := rfl
@[simp] theorem intCast_x1 (n : ℤ) : (n : R9).x1 = -n := rfl
@[simp] theorem intCast_x2 (n : ℤ) : (n : R9).x2 = -n := rfl
@[simp] theorem intCast_x3 (n : ℤ) : (n : R9).x3 = -n := rfl
@[simp] theorem intCast_x4 (n : ℤ) : (n : R9).x4 = -n := rfl
@[simp] theorem intCast_x5 (n : ℤ) : (n : R9).x5 = -n := rfl
@[simp] theorem intCast_x6 (n : ℤ) : (n : R9).x6 = -n := rfl
@[simp] theorem intCast_x7 (n : ℤ) : (n : R9).x7 = -n := rfl
@[simp] theorem intCast_x8 (n : ℤ) : (n : R9).x8 = -n := rfl

/-- Reduce an identity between numbers to nine identities between integers. -/
macro "r9_ext" : tactic =>
  `(tactic| (ext <;>
    simp only [zero_x0, zero_x1, zero_x2, zero_x3, zero_x4, zero_x5, zero_x6, zero_x7, zero_x8,
      one_x0, one_x1, one_x2, one_x3, one_x4, one_x5, one_x6, one_x7, one_x8, add_x0, add_x1,
      add_x2, add_x3, add_x4, add_x5, add_x6, add_x7, add_x8, neg_x0, neg_x1, neg_x2, neg_x3,
      neg_x4, neg_x5, neg_x6, neg_x7, neg_x8, sub_x0, sub_x1, sub_x2, sub_x3, sub_x4, sub_x5,
      sub_x6, sub_x7, sub_x8, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5, mul_x6, mul_x7,
      mul_x8, natCast_x0, natCast_x1, natCast_x2, natCast_x3, natCast_x4, natCast_x5, natCast_x6,
      natCast_x7, natCast_x8, intCast_x0, intCast_x1, intCast_x2, intCast_x3, intCast_x4,
      intCast_x5, intCast_x6, intCast_x7, intCast_x8]))

/-- The product is associative: nine identities between integer polynomials in 27 variables.
It is stated before the instance so that it is checked as a declaration of its own (inside the
instance, together with the other axioms, it runs out of the default time limit). -/
private theorem mul_assoc_aux (x y z : R9) : x * y * z = x * (y * z) := by r9_ext <;> ring

instance : CommRing R9 where
  add_assoc x y z := by r9_ext <;> ring
  zero_add x := by r9_ext <;> ring
  add_zero x := by r9_ext <;> ring
  add_comm x y := by r9_ext <;> ring
  neg_add_cancel x := by r9_ext <;> ring
  sub_eq_add_neg x y := by r9_ext <;> ring
  left_distrib x y z := by r9_ext <;> ring
  right_distrib x y z := by r9_ext <;> ring
  zero_mul x := by r9_ext <;> ring
  mul_zero x := by r9_ext <;> ring
  mul_assoc := mul_assoc_aux
  one_mul x := by r9_ext <;> ring
  mul_one x := by r9_ext <;> ring
  mul_comm x y := by r9_ext <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := rfl
  natCast_succ n := by r9_ext <;> push_cast <;> ring
  intCast_ofNat n := rfl
  intCast_negSucc n := rfl

-- stated with `ofNat(n)`, so that `simp only` finds them for the numerals `2`, `19`, …
@[simp] theorem ofNat_x0 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R9).x0 = -ofNat(n) := rfl
@[simp] theorem ofNat_x1 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R9).x1 = -ofNat(n) := rfl
@[simp] theorem ofNat_x2 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R9).x2 = -ofNat(n) := rfl
@[simp] theorem ofNat_x3 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R9).x3 = -ofNat(n) := rfl
@[simp] theorem ofNat_x4 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R9).x4 = -ofNat(n) := rfl
@[simp] theorem ofNat_x5 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R9).x5 = -ofNat(n) := rfl
@[simp] theorem ofNat_x6 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R9).x6 = -ofNat(n) := rfl
@[simp] theorem ofNat_x7 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R9).x7 = -ofNat(n) := rfl
@[simp] theorem ofNat_x8 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R9).x8 = -ofNat(n) := rfl

/-- Reduce an identity between numbers to nine identities between integers, unfolding numerals
and powers as well, and prove them by `ring`. -/
macro "r9" : tactic =>
  `(tactic| (ext <;>
    simp only [pow_succ, pow_zero, zero_x0, zero_x1, zero_x2, zero_x3, zero_x4, zero_x5, zero_x6,
      zero_x7, zero_x8, one_x0, one_x1, one_x2, one_x3, one_x4, one_x5, one_x6, one_x7, one_x8,
      add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, add_x6, add_x7, add_x8, neg_x0, neg_x1,
      neg_x2, neg_x3, neg_x4, neg_x5, neg_x6, neg_x7, neg_x8, sub_x0, sub_x1, sub_x2, sub_x3,
      sub_x4, sub_x5, sub_x6, sub_x7, sub_x8, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5,
      mul_x6, mul_x7, mul_x8, natCast_x0, natCast_x1, natCast_x2, natCast_x3, natCast_x4,
      natCast_x5, natCast_x6, natCast_x7, natCast_x8, intCast_x0, intCast_x1, intCast_x2,
      intCast_x3, intCast_x4, intCast_x5, intCast_x6, intCast_x7, intCast_x8, ofNat_x0, ofNat_x1,
      ofNat_x2, ofNat_x3, ofNat_x4, ofNat_x5, ofNat_x6, ofNat_x7, ofNat_x8] <;> ring))

/-- **Multiplying by a whole number multiplies the nine components.** (The whole number `m` is
the nonuple `(−m, …, −m)`, so this is a statement about the rule of multiplication.) -/
theorem intCast_mul (m : ℤ) (x : R9) :
    (m : R9) * x = ⟨m * x.x0, m * x.x1, m * x.x2, m * x.x3, m * x.x4, m * x.x5, m * x.x6, m * x.x7,
      m * x.x8⟩ := by
  r9

@[simp] theorem intCast_mul_x0 (m : ℤ) (x : R9) : ((m : R9) * x).x0 = m * x.x0 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x1 (m : ℤ) (x : R9) : ((m : R9) * x).x1 = m * x.x1 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x2 (m : ℤ) (x : R9) : ((m : R9) * x).x2 = m * x.x2 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x3 (m : ℤ) (x : R9) : ((m : R9) * x).x3 = m * x.x3 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x4 (m : ℤ) (x : R9) : ((m : R9) * x).x4 = m * x.x4 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x5 (m : ℤ) (x : R9) : ((m : R9) * x).x5 = m * x.x5 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x6 (m : ℤ) (x : R9) : ((m : R9) * x).x6 = m * x.x6 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x7 (m : ℤ) (x : R9) : ((m : R9) * x).x7 = m * x.x7 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x8 (m : ℤ) (x : R9) : ((m : R9) * x).x8 = m * x.x8 := by
  rw [intCast_mul]

/-- Different whole numbers are different nonuples. -/
instance : CharZero R9 where
  cast_injective m n h := by
    have := congrArg R9.x0 h
    simp only [natCast_x0] at this
    omega

theorem intCast_injective : Function.Injective (Int.cast : ℤ → R9) := by
  intro m n h
  have := congrArg R9.x0 h
  simp only [intCast_x0] at this
  omega

/-- A whole number divides a number exactly when it divides each component. -/
theorem intCast_dvd_iff (m : ℤ) (x : R9) :
    (m : R9) ∣ x ↔
      m ∣ x.x0 ∧ m ∣ x.x1 ∧ m ∣ x.x2 ∧ m ∣ x.x3 ∧ m ∣ x.x4 ∧ m ∣ x.x5 ∧ m ∣ x.x6 ∧ m ∣ x.x7 ∧
        m ∣ x.x8 := by
  constructor
  · rintro ⟨y, rfl⟩
    simp only [intCast_mul_x0, intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4,
      intCast_mul_x5, intCast_mul_x6, intCast_mul_x7, intCast_mul_x8]
    exact ⟨⟨y.x0, rfl⟩, ⟨y.x1, rfl⟩, ⟨y.x2, rfl⟩, ⟨y.x3, rfl⟩, ⟨y.x4, rfl⟩, ⟨y.x5, rfl⟩,
      ⟨y.x6, rfl⟩, ⟨y.x7, rfl⟩, ⟨y.x8, rfl⟩⟩
  · rintro ⟨⟨a0, h0⟩, ⟨a1, h1⟩, ⟨a2, h2⟩, ⟨a3, h3⟩, ⟨a4, h4⟩, ⟨a5, h5⟩, ⟨a6, h6⟩, ⟨a7, h7⟩,
      ⟨a8, h8⟩⟩
    refine ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩, ?_⟩
    rw [intCast_mul]
    ext
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8

theorem nineteen_dvd_iff (x : R9) :
    (19 : R9) ∣ x ↔ (19 : ℤ) ∣ x.x0 ∧ (19 : ℤ) ∣ x.x1 ∧ (19 : ℤ) ∣ x.x2 ∧ (19 : ℤ) ∣ x.x3 ∧
      (19 : ℤ) ∣ x.x4 ∧ (19 : ℤ) ∣ x.x5 ∧ (19 : ℤ) ∣ x.x6 ∧ (19 : ℤ) ∣ x.x7 ∧ (19 : ℤ) ∣ x.x8 := by
  have h := intCast_dvd_iff 19 x
  rwa [Int.cast_ofNat] at h

/-! ### The special numbers -/

/-- `t₁ = ζ + ζ⁻¹`, the basis number `e0`. -/
abbrev t1 : R9 := e0
/-- `t₂ = ζ² + ζ⁻²`, the basis number `e1`. -/
abbrev t2 : R9 := e1
/-- `t₄ = ζ⁴ + ζ⁻⁴`, the basis number `e2`. -/
abbrev t4 : R9 := e2
/-- `t₈ = ζ⁸ + ζ⁻⁸`, the basis number `e3`. -/
abbrev t8 : R9 := e3
/-- `t₃ = ζ³ + ζ⁻³`, the basis number `e4`. -/
abbrev t3 : R9 := e4
/-- `t₆ = ζ⁶ + ζ⁻⁶`, the basis number `e5`. -/
abbrev t6 : R9 := e5
/-- `t₇ = ζ⁷ + ζ⁻⁷`, the basis number `e6`. -/
abbrev t7 : R9 := e6
/-- `t₅ = ζ⁵ + ζ⁻⁵`, the basis number `e7`. -/
abbrev t5 : R9 := e7
/-- `t₉ = ζ⁹ + ζ⁻⁹`, the basis number `e8`. -/
abbrev t9 : R9 := e8

/-- `t_k` for `k` modulo 19: `t₀ = 2` and `t_k = t_(19−k)`. -/
def tk : Fin 19 → R9 :=
  ![2, t1, t2, t3, t4, t5, t6, t7, t8, t9, t9, t8, t7, t6, t5, t4, t3, t2, t1]

/-- **The whole table of multiplication, checked**: `t_i · t_j = t_(i+j) + t_(i−j)` for all
indices modulo 19 (361 products). -/
theorem tk_mul : ∀ i j : Fin 19, tk i * tk j = tk (i + j) + tk (i - j) := by decide +kernel

theorem tk_neg : ∀ i : Fin 19, tk (-i) = tk i := by decide +kernel

theorem t1_sq : t1 * t1 = t2 + 2 := by decide
theorem t1_mul_t2 : t1 * t2 = t3 + t1 := by decide
theorem t9_sq : t9 * t9 = t1 + 2 := by decide
theorem t_sum : t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 = -1 := by decide

/-- Every number is `x0·e0 + x1·e1 + … + x8·e8`. -/
theorem eq_components (x : R9) :
    x = (x.x0 : R9) * e0 + (x.x1 : R9) * e1 + (x.x2 : R9) * e2 + (x.x3 : R9) * e3 +
      (x.x4 : R9) * e4 + (x.x5 : R9) * e5 + (x.x6 : R9) * e6 + (x.x7 : R9) * e7 + (x.x8 : R9) * e8
      := by
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8]; r9

/-! ### The conjugation -/

@[simp] theorem shf_x0 (x : R9) : (shf x).x0 = x.x8 := rfl
@[simp] theorem shf_x1 (x : R9) : (shf x).x1 = x.x0 := rfl
@[simp] theorem shf_x2 (x : R9) : (shf x).x2 = x.x1 := rfl
@[simp] theorem shf_x3 (x : R9) : (shf x).x3 = x.x2 := rfl
@[simp] theorem shf_x4 (x : R9) : (shf x).x4 = x.x3 := rfl
@[simp] theorem shf_x5 (x : R9) : (shf x).x5 = x.x4 := rfl
@[simp] theorem shf_x6 (x : R9) : (shf x).x6 = x.x5 := rfl
@[simp] theorem shf_x7 (x : R9) : (shf x).x7 = x.x6 := rfl
@[simp] theorem shf_x8 (x : R9) : (shf x).x8 = x.x7 := rfl

/-- The conjugation `ζ ↦ ζ²`: the cyclic shift
`(x0, …, x8) ↦ (x8, x0, x1, x2, x3, x4, x5, x6, x7)`. Its underlying function is `shf` of
`Core.lean`. -/
def sh : R9 →+* R9 where
  toFun := shf
  map_one' := by decide
  map_zero' := by decide
  map_add' x y := by ext <;> simp only [shf_x0, shf_x1, shf_x2, shf_x3, shf_x4, shf_x5, shf_x6,
    shf_x7, shf_x8, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, add_x6, add_x7, add_x8]
  map_mul' x y := by ext <;> simp only [shf_x0, shf_x1, shf_x2, shf_x3, shf_x4, shf_x5, shf_x6,
    shf_x7, shf_x8, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5, mul_x6, mul_x7, mul_x8] <;> ring

theorem sh_eq_shf (x : R9) : sh x = shf x := rfl

@[simp] theorem sh_x0 (x : R9) : (sh x).x0 = x.x8 := rfl
@[simp] theorem sh_x1 (x : R9) : (sh x).x1 = x.x0 := rfl
@[simp] theorem sh_x2 (x : R9) : (sh x).x2 = x.x1 := rfl
@[simp] theorem sh_x3 (x : R9) : (sh x).x3 = x.x2 := rfl
@[simp] theorem sh_x4 (x : R9) : (sh x).x4 = x.x3 := rfl
@[simp] theorem sh_x5 (x : R9) : (sh x).x5 = x.x4 := rfl
@[simp] theorem sh_x6 (x : R9) : (sh x).x6 = x.x5 := rfl
@[simp] theorem sh_x7 (x : R9) : (sh x).x7 = x.x6 := rfl
@[simp] theorem sh_x8 (x : R9) : (sh x).x8 = x.x7 := rfl

theorem sh_e0 : sh e0 = e1 := by decide
theorem sh_e1 : sh e1 = e2 := by decide
theorem sh_e2 : sh e2 = e3 := by decide
theorem sh_e3 : sh e3 = e4 := by decide
theorem sh_e4 : sh e4 = e5 := by decide
theorem sh_e5 : sh e5 = e6 := by decide
theorem sh_e6 : sh e6 = e7 := by decide
theorem sh_e7 : sh e7 = e8 := by decide
theorem sh_e8 : sh e8 = e0 := by decide

/-- The conjugation doubles the index: it takes `t_k` to `t_(2k)`. -/
theorem sh_tk : ∀ k : Fin 19, sh (tk k) = tk (2 * k) := by decide +kernel

/-- Nine shifts are the identity. -/
theorem sh_nine (x : R9) : sh (sh (sh (sh (sh (sh (sh (sh (sh x)))))))) = x := rfl

theorem sh_intCast (n : ℤ) : sh (n : R9) = n := map_intCast sh n

theorem sh_injective : Function.Injective sh := by
  intro x y h
  have := congrArg (fun z => sh (sh (sh (sh (sh (sh (sh (sh z)))))))) h
  simpa only [sh_nine] using this

/-- A number fixed by the shift is a whole number: its nine components are equal. -/
theorem eq_intCast_of_sh_eq {z : R9} (h : sh z = z) : z = ((-z.x0 : ℤ) : R9) := by
  have h1 := congrArg R9.x1 h
  have h2 := congrArg R9.x2 h
  have h3 := congrArg R9.x3 h
  have h4 := congrArg R9.x4 h
  have h5 := congrArg R9.x5 h
  have h6 := congrArg R9.x6 h
  have h7 := congrArg R9.x7 h
  have h8 := congrArg R9.x8 h
  simp only [sh_x1, sh_x2, sh_x3, sh_x4, sh_x5, sh_x6, sh_x7, sh_x8] at h1 h2 h3 h4 h5 h6 h7 h8
  ext <;> simp only [intCast_x0, intCast_x1, intCast_x2, intCast_x3, intCast_x4, intCast_x5,
    intCast_x6, intCast_x7, intCast_x8] <;> omega

/-! ### The trace form -/

/-- The trace form of `Core.lean` (the sum of the squares of the nine conjugates, as a form in
the components), written with squares. -/
theorem T_eq (x : R9) :
    T x = 19 * (x.x0 ^ 2 + x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 + x.x4 ^ 2 + x.x5 ^ 2 + x.x6 ^ 2 +
        x.x7 ^ 2 + x.x8 ^ 2) - 2 * (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7 + x.x8) ^
        2 := by
  simp only [T]; ring

/-- The trace form as a sum of squares. -/
theorem T_eq_sumSq (x : R9) :
    T x = x.x0 ^ 2 + x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 + x.x4 ^ 2 + x.x5 ^ 2 + x.x6 ^ 2 + x.x7 ^ 2 +
      x.x8 ^ 2 +
      2 * ((x.x0 - x.x1) ^ 2 + (x.x0 - x.x2) ^ 2 + (x.x0 - x.x3) ^ 2 + (x.x0 - x.x4) ^ 2 +
        (x.x0 - x.x5) ^ 2 + (x.x0 - x.x6) ^ 2 + (x.x0 - x.x7) ^ 2 + (x.x0 - x.x8) ^ 2 +
        (x.x1 - x.x2) ^ 2 + (x.x1 - x.x3) ^ 2 + (x.x1 - x.x4) ^ 2 + (x.x1 - x.x5) ^ 2 +
        (x.x1 - x.x6) ^ 2 + (x.x1 - x.x7) ^ 2 + (x.x1 - x.x8) ^ 2 + (x.x2 - x.x3) ^ 2 +
        (x.x2 - x.x4) ^ 2 + (x.x2 - x.x5) ^ 2 + (x.x2 - x.x6) ^ 2 + (x.x2 - x.x7) ^ 2 +
        (x.x2 - x.x8) ^ 2 + (x.x3 - x.x4) ^ 2 + (x.x3 - x.x5) ^ 2 + (x.x3 - x.x6) ^ 2 +
        (x.x3 - x.x7) ^ 2 + (x.x3 - x.x8) ^ 2 + (x.x4 - x.x5) ^ 2 + (x.x4 - x.x6) ^ 2 +
        (x.x4 - x.x7) ^ 2 + (x.x4 - x.x8) ^ 2 + (x.x5 - x.x6) ^ 2 + (x.x5 - x.x7) ^ 2 +
        (x.x5 - x.x8) ^ 2 + (x.x6 - x.x7) ^ 2 + (x.x6 - x.x8) ^ 2 + (x.x7 - x.x8) ^ 2) := by
  simp only [T]; ring

theorem T_nonneg (x : R9) : 0 ≤ T x := by
  rw [T_eq_sumSq]; positivity

theorem T_zero : T 0 = 0 := by decide
theorem T_one : T 1 = 9 := by decide

/-- The trace form vanishes only at zero. -/
theorem T_eq_zero_iff (x : R9) : T x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [T_eq_sumSq] at h
    have hD : 0 ≤ (x.x0 - x.x1) ^ 2 + (x.x0 - x.x2) ^ 2 + (x.x0 - x.x3) ^ 2 + (x.x0 - x.x4) ^ 2 +
        (x.x0 - x.x5) ^ 2 + (x.x0 - x.x6) ^ 2 + (x.x0 - x.x7) ^ 2 + (x.x0 - x.x8) ^ 2 +
        (x.x1 - x.x2) ^ 2 + (x.x1 - x.x3) ^ 2 + (x.x1 - x.x4) ^ 2 + (x.x1 - x.x5) ^ 2 +
        (x.x1 - x.x6) ^ 2 + (x.x1 - x.x7) ^ 2 + (x.x1 - x.x8) ^ 2 + (x.x2 - x.x3) ^ 2 +
        (x.x2 - x.x4) ^ 2 + (x.x2 - x.x5) ^ 2 + (x.x2 - x.x6) ^ 2 + (x.x2 - x.x7) ^ 2 +
        (x.x2 - x.x8) ^ 2 + (x.x3 - x.x4) ^ 2 + (x.x3 - x.x5) ^ 2 + (x.x3 - x.x6) ^ 2 +
        (x.x3 - x.x7) ^ 2 + (x.x3 - x.x8) ^ 2 + (x.x4 - x.x5) ^ 2 + (x.x4 - x.x6) ^ 2 +
        (x.x4 - x.x7) ^ 2 + (x.x4 - x.x8) ^ 2 + (x.x5 - x.x6) ^ 2 + (x.x5 - x.x7) ^ 2 +
        (x.x5 - x.x8) ^ 2 + (x.x6 - x.x7) ^ 2 + (x.x6 - x.x8) ^ 2 + (x.x7 - x.x8) ^ 2 := by
      positivity
    have h0 := sq_nonneg x.x0
    have h1 := sq_nonneg x.x1
    have h2 := sq_nonneg x.x2
    have h3 := sq_nonneg x.x3
    have h4 := sq_nonneg x.x4
    have h5 := sq_nonneg x.x5
    have h6 := sq_nonneg x.x6
    have h7 := sq_nonneg x.x7
    have h8 := sq_nonneg x.x8
    have e0 : x.x0 ^ 2 = 0 := by linarith
    have e1 : x.x1 ^ 2 = 0 := by linarith
    have e2 : x.x2 ^ 2 = 0 := by linarith
    have e3 : x.x3 ^ 2 = 0 := by linarith
    have e4 : x.x4 ^ 2 = 0 := by linarith
    have e5 : x.x5 ^ 2 = 0 := by linarith
    have e6 : x.x6 ^ 2 = 0 := by linarith
    have e7 : x.x7 ^ 2 = 0 := by linarith
    have e8 : x.x8 ^ 2 = 0 := by linarith
    ext
    · exact pow_eq_zero_iff two_ne_zero |>.mp e0
    · exact pow_eq_zero_iff two_ne_zero |>.mp e1
    · exact pow_eq_zero_iff two_ne_zero |>.mp e2
    · exact pow_eq_zero_iff two_ne_zero |>.mp e3
    · exact pow_eq_zero_iff two_ne_zero |>.mp e4
    · exact pow_eq_zero_iff two_ne_zero |>.mp e5
    · exact pow_eq_zero_iff two_ne_zero |>.mp e6
    · exact pow_eq_zero_iff two_ne_zero |>.mp e7
    · exact pow_eq_zero_iff two_ne_zero |>.mp e8
  · rintro rfl
    exact T_zero

theorem T_pos {x : R9} (hx : x ≠ 0) : 0 < T x :=
  lt_of_le_of_ne (T_nonneg x) (fun h => hx ((T_eq_zero_iff x).mp h.symm))

theorem T_sh (x : R9) : T (sh x) = T x := by
  simp only [T, sh_x0, sh_x1, sh_x2, sh_x3, sh_x4, sh_x5, sh_x6, sh_x7, sh_x8]; ring

theorem T_neg (x : R9) : T (-x) = T x := by
  simp only [T, neg_x0, neg_x1, neg_x2, neg_x3, neg_x4, neg_x5, neg_x6, neg_x7, neg_x8]; ring

theorem T_intCast (n : ℤ) : T (n : R9) = 9 * n ^ 2 := by
  simp only [T, intCast_x0, intCast_x1, intCast_x2, intCast_x3, intCast_x4, intCast_x5, intCast_x6,
    intCast_x7, intCast_x8]; ring

theorem T_intCast_mul (m : ℤ) (x : R9) : T ((m : R9) * x) = m ^ 2 * T x := by
  simp only [T, intCast_mul_x0, intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4,
    intCast_mul_x5, intCast_mul_x6, intCast_mul_x7, intCast_mul_x8]
  ring

/-- **The form `T` is the trace of the square**: the nine conjugates of `x²` add up to `T x`. -/
theorem tr_sq (x : R9) :
    x * x + sh (x * x) + sh (sh (x * x)) + sh (sh (sh (x * x))) + sh (sh (sh (sh (x * x)))) +
      sh (sh (sh (sh (sh (x * x))))) + sh (sh (sh (sh (sh (sh (x * x)))))) +
      sh (sh (sh (sh (sh (sh (sh (x * x))))))) + sh (sh (sh (sh (sh (sh (sh (sh (x * x)))))))) =
      ((T x : ℤ) : R9) := by
  ext <;> simp only [T, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, add_x6, add_x7, add_x8,
    sh_x0, sh_x1, sh_x2, sh_x3, sh_x4, sh_x5, sh_x6, sh_x7, sh_x8, mul_x0, mul_x1, mul_x2, mul_x3,
    mul_x4, mul_x5, mul_x6, mul_x7, mul_x8, intCast_x0, intCast_x1, intCast_x2, intCast_x3,
    intCast_x4, intCast_x5, intCast_x6, intCast_x7, intCast_x8] <;> ring

/-! ### The norm -/

-- `maxRecDepth`: when Lean prepares the unfolding lemma of a definition (for `rw [prodConj]`,
-- `simp only [prodConj]`) it compares the two sides with the rule of multiplication unfolded;
-- for a product of six or more numbers that is nested deeper than the default limit allows
set_option maxRecDepth 8000 in
/-- The product of the nine conjugates of a number. -/
def prodConj (x : R9) : R9 :=
  x * sh x * sh (sh x) * sh (sh (sh x)) * sh (sh (sh (sh x))) * sh (sh (sh (sh (sh x)))) *
    sh (sh (sh (sh (sh (sh x))))) * sh (sh (sh (sh (sh (sh (sh x)))))) *
    sh (sh (sh (sh (sh (sh (sh (sh x)))))))

theorem prodConj_mul (x y : R9) : prodConj (x * y) = prodConj x * prodConj y := by
  simp only [prodConj, map_mul]; ring

theorem prodConj_sh (x : R9) : prodConj (sh x) = prodConj x := by
  simp only [prodConj, sh_nine]; ring

/-- The degree is odd: the product of the nine conjugates changes sign with the number. -/
theorem prodConj_neg (x : R9) : prodConj (-x) = -prodConj x := by
  simp only [prodConj, map_neg]; ring

/-- The product of the nine conjugates is fixed by the conjugation. -/
theorem sh_prodConj (x : R9) : sh (prodConj x) = prodConj x := by
  simp only [prodConj, map_mul, sh_nine]; ring

/-- The norm: the product of the nine conjugates, which is a whole number. No form of degree
nine is written down: the product is fixed by the shift, so its nine components are equal, and
the norm is minus the first of them (the whole number `n` is the nonuple of nine `−n`). -/
def Nm (x : R9) : ℤ := -(prodConj x).x0

/-- **The norm is the product of the nine conjugates.** -/
theorem prodConj_eq_Nm (x : R9) : prodConj x = ((Nm x : ℤ) : R9) :=
  eq_intCast_of_sh_eq (sh_prodConj x)

/-- **The norm is multiplicative.** -/
theorem Nm_mul (x y : R9) : Nm (x * y) = Nm x * Nm y := by
  apply intCast_injective
  rw [Int.cast_mul, ← prodConj_eq_Nm, ← prodConj_eq_Nm, ← prodConj_eq_Nm, prodConj_mul]

theorem Nm_zero : Nm 0 = 0 := by decide +kernel
theorem Nm_one : Nm 1 = 1 := by decide +kernel
theorem Nm_e0 : Nm e0 = -1 := by decide +kernel
theorem Nm_e1 : Nm e1 = -1 := by decide +kernel
theorem Nm_e2 : Nm e2 = -1 := by decide +kernel
theorem Nm_e3 : Nm e3 = -1 := by decide +kernel
theorem Nm_e4 : Nm e4 = -1 := by decide +kernel
theorem Nm_e5 : Nm e5 = -1 := by decide +kernel
theorem Nm_e6 : Nm e6 = -1 := by decide +kernel
theorem Nm_e7 : Nm e7 = -1 := by decide +kernel
theorem Nm_e8 : Nm e8 = -1 := by decide +kernel

theorem Nm_sh (x : R9) : Nm (sh x) = Nm x := by
  simp only [Nm, prodConj_sh]

/-- The norm has odd degree: it changes sign with its argument. -/
theorem Nm_neg (x : R9) : Nm (-x) = -Nm x := by
  simp only [Nm, prodConj_neg, neg_x0]

theorem Nm_intCast (n : ℤ) : Nm (n : R9) = n ^ 9 := by
  apply intCast_injective
  rw [← prodConj_eq_Nm, Int.cast_pow]
  simp only [prodConj, sh_intCast]
  ring

theorem Nm_intCast_mul (m : ℤ) (x : R9) : Nm ((m : R9) * x) = m ^ 9 * Nm x := by
  rw [Nm_mul, Nm_intCast]

theorem Nm_pow (x : R9) (n : ℕ) : Nm (x ^ n) = Nm x ^ n := by
  induction n with
  | zero => simp [Nm_one]
  | succ n ih => rw [pow_succ, pow_succ, Nm_mul, ih]

theorem Nm_dvd {x y : R9} (h : x ∣ y) : Nm x ∣ Nm y := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨Nm z, Nm_mul x z⟩

set_option maxRecDepth 8000 in
/-- The product of the other eight conjugates: `x · adj x = Nm x`. -/
def adj (x : R9) : R9 :=
  sh x * sh (sh x) * sh (sh (sh x)) * sh (sh (sh (sh x))) * sh (sh (sh (sh (sh x)))) *
    sh (sh (sh (sh (sh (sh x))))) * sh (sh (sh (sh (sh (sh (sh x)))))) *
    sh (sh (sh (sh (sh (sh (sh (sh x)))))))

theorem mul_adj (x : R9) : x * adj x = ((Nm x : ℤ) : R9) := by
  rw [← prodConj_eq_Nm, prodConj, adj]; ring

theorem Nm_adj (x : R9) : Nm (adj x) = Nm x ^ 8 := by
  simp only [adj, Nm_mul, Nm_sh]; ring

/-- Congruent numbers have congruent products of conjugates. -/
theorem prodConj_sub_dvd (m : ℤ) {x y : R9} (h : (m : R9) ∣ x - y) :
    (m : R9) ∣ prodConj x - prodConj y := by
  have hs : ∀ {u v : R9}, (m : R9) ∣ u - v → (m : R9) ∣ sh u - sh v := by
    intro u v huv
    have := map_dvd sh huv
    rwa [sh_intCast, map_sub] at this
  have h1 := hs h
  have h2 := hs h1
  have h3 := hs h2
  have h4 := hs h3
  have h5 := hs h4
  have h6 := hs h5
  have h7 := hs h6
  have h8 := hs h7
  simp only [prodConj]
  exact dvd_mul_sub_mul (dvd_mul_sub_mul (dvd_mul_sub_mul (dvd_mul_sub_mul (dvd_mul_sub_mul
    (dvd_mul_sub_mul (dvd_mul_sub_mul (dvd_mul_sub_mul h h1) h2) h3) h4) h5) h6) h7) h8

/-- **Congruent numbers have congruent norms.** -/
theorem Nm_sub_dvd (m : ℤ) {x y : R9} (h : (m : R9) ∣ x - y) : m ∣ Nm x - Nm y := by
  have h1 := prodConj_sub_dvd m h
  rw [prodConj_eq_Nm, prodConj_eq_Nm, ← Int.cast_sub, intCast_dvd_iff] at h1
  have h2 := h1.1
  rw [intCast_x0] at h2
  exact (dvd_neg).mp h2

/-- The product of the nine conjugates, taken in two steps along the chain of subfields:
`y = x · sh³x · sh⁶x` (fixed by `sh³`), and `y · sh y · sh²y`. -/
theorem prodConj_eq_tower (x : R9) :
    prodConj x =
      x * sh (sh (sh x)) * sh (sh (sh (sh (sh (sh x))))) * sh (x * sh (sh (sh x)) *
        sh (sh (sh (sh (sh (sh x)))))) * sh (sh (x * sh (sh (sh x)) *
        sh (sh (sh (sh (sh (sh x))))))) := by
  simp only [prodConj, map_mul]; ring

/-- **The norm is the function `nmf` of `Core.lean`**, which computes it with four
multiplications (and two shifts by three, then two shifts) instead of eight. -/
theorem Nm_eq_nmf (x : R9) : Nm x = nmf x := by
  unfold nmf
  simp only [← sh_eq_shf]
  rw [Nm, prodConj_eq_tower]

/-! ### The norm vanishes only at zero

As for eight components, the descent goes through the prime above 19: the number `μ = 2 − t₁`
of norm 19, whose ninth power is 19 times a unit. Modulo `μ` every basis number is 2, so a
number is congruent to twice the sum of its components, and `μ` divides it exactly when 19
divides that sum. (For six components the descent used the prime 2: an even norm forces even
components. That would be available here as well, because 2 stays prime in these numbers:
`2` has order 18 modulo 19. This is classical, recalled and neither proved nor used in this
file; the argument through `μ` is the one that works for every prime.) -/

/-- `μ = 2 − t₁`: a number of norm 19. -/
def μ : R9 := ⟨-3, -2, -2, -2, -2, -2, -2, -2, -2⟩

theorem μ_eq : μ = 2 - t1 := by decide

theorem Nm_μ : Nm μ = 19 := by decide +kernel

/-- The unit `μ⁹/19`. -/
def κ : R9 := ⟨-4862, -884, -2108, -2558, -3536, -2516, -2567, -2720, -2559⟩

/-- The inverse of `κ`. -/
def κi : R9 :=
  ⟨-52587125, -204649554, -732289709, -1824092349, -439708152, -1360398795, -1627861265,
    -1050687765, -1927828296⟩

theorem κ_mul_κi : κ * κi = 1 := by decide +kernel

/-- **19 is the ninth power of `μ`, up to a unit** (19 is totally ramified). -/
theorem μ_pow_nine : μ ^ 9 = 19 * κ := by decide +kernel

theorem nineteen_eq : (19 : R9) = μ ^ 9 * κi := by
  rw [μ_pow_nine, mul_assoc, κ_mul_κi, mul_one]

theorem prime_nineteen : Prime (19 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

/-- The sum of the nine components. -/
def sumc (x : R9) : ℤ := x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7 + x.x8

theorem sumc_zero : sumc 0 = 0 := by decide

/-- The sum of the components of a product: twice the product of the sums, up to a multiple
of 19. -/
theorem sumc_mul (x y : R9) :
    sumc (x * y) = 2 * sumc x * sumc y -
      19 * (x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5 +
        x.x6 * y.x6 + x.x7 * y.x7 + x.x8 * y.x8) := by
  simp only [sumc, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5, mul_x6, mul_x7, mul_x8]
  ring

theorem sumc_sh (x : R9) : sumc (sh x) = sumc x := by
  simp only [sumc, sh_x0, sh_x1, sh_x2, sh_x3, sh_x4, sh_x5, sh_x6, sh_x7, sh_x8]
  ring

/-- Modulo 19, the sum of the components of a product is twice the product of the sums. -/
theorem sumc_mul_modEq (x y : R9) : sumc (x * y) ≡ 2 * sumc x * sumc y [ZMOD 19] := by
  rw [Int.modEq_iff_dvd, sumc_mul]
  exact ⟨x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5 +
    x.x6 * y.x6 + x.x7 * y.x7 + x.x8 * y.x8, by ring⟩

/-- One step of the product of the conjugates: multiplying by a number with the same sum of
components as `x`. -/
theorem sumc_mul_modEq_step {a x y : R9} {m : ℤ} (h : sumc a ≡ m [ZMOD 19])
    (hy : sumc y = sumc x) : sumc (a * y) ≡ 2 * m * sumc x [ZMOD 19] := by
  have h1 := sumc_mul_modEq a y
  rw [hy] at h1
  exact h1.trans ((h.mul_left 2).mul_right _)

/-- Modulo 19, the sum of the components of the product of the nine conjugates of `x` is
`2⁸` times the ninth power of the sum of the components of `x`. -/
theorem sumc_prodConj (x : R9) : sumc (prodConj x) ≡ 2 ^ 8 * sumc x ^ 9 [ZMOD 19] := by
  have s : ∀ y : R9, sumc y = sumc x → sumc (sh y) = sumc x := fun y h => (sumc_sh y).trans h
  have s1 := s x rfl
  have s2 := s _ s1
  have s3 := s _ s2
  have s4 := s _ s3
  have s5 := s _ s4
  have s6 := s _ s5
  have s7 := s _ s6
  have s8 := s _ s7
  have c := sumc_mul_modEq_step (sumc_mul_modEq_step (sumc_mul_modEq_step (sumc_mul_modEq_step
    (sumc_mul_modEq_step (sumc_mul_modEq_step (sumc_mul_modEq_step (sumc_mul_modEq_step
    (Int.ModEq.refl (sumc x)) s1) s2) s3) s4) s5) s6) s7) s8
  have e : 2 ^ 8 * sumc x ^ 9 =
      2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * sumc x * sumc x) * sumc x) * sumc x) * sumc x) *
        sumc x) * sumc x) * sumc x) * sumc x := by
    ring
  rw [prodConj, e]
  exact c

/-! Every basis number is congruent to 2 modulo `μ`. The nine quotients `(e_i − 2)/μ` were
computed outside Lean (`experiments/path_x_real.py`); each identity is checked here. -/

theorem e0_sub_two : e0 - 2 = μ * ⟨1, 1, 1, 1, 1, 1, 1, 1, 1⟩ := by decide
theorem e1_sub_two : e1 - 2 = μ * ⟨1, 2, 2, 2, 2, 2, 2, 2, 2⟩ := by decide
theorem e2_sub_two : e2 - 2 = μ * ⟨1, 2, 4, 4, 3, 4, 4, 4, 4⟩ := by decide
theorem e3_sub_two : e3 - 2 = μ * ⟨1, 2, 4, 8, 3, 6, 7, 5, 8⟩ := by decide
theorem e4_sub_two : e4 - 2 = μ * ⟨1, 2, 3, 3, 3, 3, 3, 3, 3⟩ := by decide
theorem e5_sub_two : e5 - 2 = μ * ⟨1, 2, 4, 6, 3, 6, 6, 5, 6⟩ := by decide
theorem e6_sub_two : e6 - 2 = μ * ⟨1, 2, 4, 7, 3, 6, 7, 5, 7⟩ := by decide
theorem e7_sub_two : e7 - 2 = μ * ⟨1, 2, 4, 5, 3, 5, 5, 5, 5⟩ := by decide
theorem e8_sub_two : e8 - 2 = μ * ⟨1, 2, 4, 8, 3, 6, 7, 5, 9⟩ := by decide

/-- **Modulo `μ` every number is twice the sum of its components** (every basis number is
congruent to 2, because `t_k − 2` is `t₁ − 2` times a number). -/
theorem μ_dvd_sub (x : R9) : μ ∣ x - ((2 * sumc x : ℤ) : R9) := by
  have e : x - ((2 * sumc x : ℤ) : R9) =
      (x.x0 : R9) * (e0 - 2) + (x.x1 : R9) * (e1 - 2) + (x.x2 : R9) * (e2 - 2) +
        (x.x3 : R9) * (e3 - 2) + (x.x4 : R9) * (e4 - 2) + (x.x5 : R9) * (e5 - 2) +
        (x.x6 : R9) * (e6 - 2) + (x.x7 : R9) * (e7 - 2) + (x.x8 : R9) * (e8 - 2) := by
    simp only [sumc, e0, e1, e2, e3, e4, e5, e6, e7, e8]; r9
  rw [e]
  have d0 : μ ∣ (x.x0 : R9) * (e0 - 2) := (Dvd.intro _ e0_sub_two.symm).mul_left _
  have d1 : μ ∣ (x.x1 : R9) * (e1 - 2) := (Dvd.intro _ e1_sub_two.symm).mul_left _
  have d2 : μ ∣ (x.x2 : R9) * (e2 - 2) := (Dvd.intro _ e2_sub_two.symm).mul_left _
  have d3 : μ ∣ (x.x3 : R9) * (e3 - 2) := (Dvd.intro _ e3_sub_two.symm).mul_left _
  have d4 : μ ∣ (x.x4 : R9) * (e4 - 2) := (Dvd.intro _ e4_sub_two.symm).mul_left _
  have d5 : μ ∣ (x.x5 : R9) * (e5 - 2) := (Dvd.intro _ e5_sub_two.symm).mul_left _
  have d6 : μ ∣ (x.x6 : R9) * (e6 - 2) := (Dvd.intro _ e6_sub_two.symm).mul_left _
  have d7 : μ ∣ (x.x7 : R9) * (e7 - 2) := (Dvd.intro _ e7_sub_two.symm).mul_left _
  have d8 : μ ∣ (x.x8 : R9) * (e8 - 2) := (Dvd.intro _ e8_sub_two.symm).mul_left _
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
    (dvd_add d0 d1) d2) d3) d4) d5) d6) d7) d8

/-- `μ` divides a whole number exactly when 19 does. -/
theorem μ_dvd_intCast (m : ℤ) : μ ∣ (m : R9) ↔ (19 : ℤ) ∣ m := by
  constructor
  · intro h
    have h1 := Nm_dvd h
    rw [Nm_μ, Nm_intCast] at h1
    exact prime_nineteen.dvd_of_dvd_pow h1
  · rintro ⟨k, rfl⟩
    refine ⟨μ ^ 8 * κi * (k : R9), ?_⟩
    rw [Int.cast_mul, Int.cast_ofNat, nineteen_eq]
    ring

/-- **`μ` divides a number exactly when 19 divides the sum of its components.** -/
theorem μ_dvd_iff (x : R9) : μ ∣ x ↔ (19 : ℤ) ∣ sumc x := by
  rw [dvd_iff_dvd_of_dvd_sub (μ_dvd_sub x), μ_dvd_intCast]
  omega

/-- A number of norm zero is divisible by `μ`. -/
theorem μ_dvd_of_Nm_eq_zero {x : R9} (h : Nm x = 0) : μ ∣ x := by
  rw [μ_dvd_iff]
  have h0 : prodConj x = 0 := by rw [prodConj_eq_Nm, h, Int.cast_zero]
  have h1 := sumc_prodConj x
  rw [h0, sumc_zero, Int.modEq_iff_dvd, sub_zero] at h1
  have h2 : (19 : ℤ) ∣ sumc x ^ 9 := by
    generalize sumc x ^ 9 = t at h1
    omega
  exact prime_nineteen.dvd_of_dvd_pow h2

/-- A number of norm zero is divisible by every power of `μ`, with a quotient of norm zero. -/
theorem exists_μ_pow_mul (k : ℕ) : ∀ x : R9, Nm x = 0 → ∃ y : R9, x = μ ^ k * y ∧ Nm y = 0 := by
  induction k with
  | zero =>
    intro x h
    exact ⟨x, by rw [pow_zero, one_mul], h⟩
  | succ k ih =>
    intro x h
    obtain ⟨y, hx, hy⟩ := ih x h
    obtain ⟨z, hz⟩ := μ_dvd_of_Nm_eq_zero hy
    refine ⟨z, by rw [hx, hz, pow_succ, mul_assoc], ?_⟩
    rw [hz, Nm_mul, Nm_μ] at hy
    omega

/-- Descent: a number of norm zero is 19 times a number of norm zero (it is divisible by `μ⁹`,
which is 19 times a unit), and the trace form of the quotient is smaller by the factor `19²`. -/
theorem eq_zero_of_Nm_eq_zero_aux (n : ℕ) : ∀ x : R9, T x ≤ n → Nm x = 0 → x = 0 := by
  induction n with
  | zero =>
    intro x hT _
    exact (T_eq_zero_iff x).mp (le_antisymm (by exact_mod_cast hT) (T_nonneg x))
  | succ n ih =>
    intro x hT hN
    obtain ⟨y, hx, hy⟩ := exists_μ_pow_mul 9 x hN
    have hx' : x = ((19 : ℤ) : R9) * (κ * y) := by
      rw [hx, μ_pow_nine, Int.cast_ofNat, mul_assoc]
    have hN' : Nm (κ * y) = 0 := by rw [Nm_mul, hy, mul_zero]
    have hT' : T x = 19 ^ 2 * T (κ * y) := by rw [hx', T_intCast_mul]
    have h0 := T_nonneg (κ * y)
    have hz : κ * y = 0 := by
      refine ih _ ?_ hN'
      push_cast at hT
      omega
    rw [hx', hz, mul_zero]

/-- **The norm vanishes only at zero.** -/
theorem Nm_eq_zero_iff (x : R9) : Nm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact eq_zero_of_Nm_eq_zero_aux (T x).toNat x (by have := T_nonneg x; omega) h
  · rintro rfl
    exact Nm_zero

theorem Nm_ne_zero {x : R9} (hx : x ≠ 0) : Nm x ≠ 0 := fun h => hx ((Nm_eq_zero_iff x).mp h)

/-! ### No zero divisors; units -/

instance : Nontrivial R9 := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors R9 where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have h1 : Nm x * Nm y = 0 := by rw [← Nm_mul, h, Nm_zero]
    rcases Int.mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl ((Nm_eq_zero_iff x).mp h2)
    · exact Or.inr ((Nm_eq_zero_iff y).mp h2)

instance : IsDomain R9 := NoZeroDivisors.to_isDomain R9

/-- **A number has an inverse exactly when its norm is `1` or `−1`.** -/
theorem isUnit_iff_Nm (x : R9) : IsUnit x ↔ Nm x = 1 ∨ Nm x = -1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : Nm (u : R9) * Nm ((u⁻¹ : R9ˣ) : R9) = 1 := by
      rw [← Nm_mul, Units.mul_inv, Nm_one]
    exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h1)
  · intro h
    have e := mul_adj x
    rcases h with h | h
    · refine IsUnit.of_mul_eq_one (adj x) ?_
      rw [e, h, Int.cast_one]
    · refine IsUnit.of_mul_eq_one (-adj x) ?_
      rw [mul_neg, e, h, Int.cast_neg, Int.cast_one, neg_neg]

/-! ### The nine conjugations -/

/-- A product over nine indices, written out (Mathlib stops at eight). -/
theorem prod_univ_nine {M : Type*} [CommMonoid M] (f : Fin 9 → M) :
    ∏ i, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_eight]
  rfl

/-- A sum over nine indices, written out (Mathlib stops at eight). -/
theorem sum_univ_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- The nine conjugations: the powers of the shift. -/
def conjs : Fin 9 → R9 →+* R9 :=
  ![RingHom.id R9, sh, sh.comp sh, sh.comp (sh.comp sh), sh.comp (sh.comp (sh.comp sh)),
    sh.comp (sh.comp (sh.comp (sh.comp sh))), sh.comp (sh.comp (sh.comp (sh.comp (sh.comp sh)))),
    sh.comp (sh.comp (sh.comp (sh.comp (sh.comp (sh.comp sh))))),
    sh.comp (sh.comp (sh.comp (sh.comp (sh.comp (sh.comp (sh.comp sh))))))]

@[simp] theorem conjs_zero (x : R9) : conjs 0 x = x := rfl
@[simp] theorem conjs_one (x : R9) : conjs 1 x = sh x := rfl
@[simp] theorem conjs_two (x : R9) : conjs 2 x = sh (sh x) := rfl
@[simp] theorem conjs_three (x : R9) : conjs 3 x = sh (sh (sh x)) := rfl
@[simp] theorem conjs_four (x : R9) : conjs 4 x = sh (sh (sh (sh x))) := rfl
@[simp] theorem conjs_five (x : R9) : conjs 5 x = sh (sh (sh (sh (sh x)))) := rfl
@[simp] theorem conjs_six (x : R9) : conjs 6 x = sh (sh (sh (sh (sh (sh x))))) := rfl
@[simp] theorem conjs_seven (x : R9) : conjs 7 x = sh (sh (sh (sh (sh (sh (sh x)))))) := rfl
@[simp] theorem conjs_eight (x : R9) : conjs 8 x = sh (sh (sh (sh (sh (sh (sh (sh x))))))) := rfl

/-- The nine conjugations, the norm and the trace form, in the form used by
`Fermat/Kummer/Conjugations.lean`. -/
def conj9 : Fermat.Kummer.Conjugations R9 9 where
  σ := conjs
  N := Nm
  norm_eq a := by
    rw [prod_univ_nine, conjs_zero, conjs_one, conjs_two, conjs_three, conjs_four, conjs_five,
      conjs_six, conjs_seven, conjs_eight, ← prodConj_eq_Nm a, prodConj]
  tr_sq_nonneg x := ⟨T x, T_nonneg x, by
    rw [sum_univ_nine, conjs_zero, conjs_one, conjs_two, conjs_three, conjs_four, conjs_five,
      conjs_six, conjs_seven, conjs_eight, tr_sq]⟩

@[simp] theorem conj9_N (x : R9) : conj9.N x = Nm x := rfl
@[simp] theorem conj9_σ (i : Fin 9) : conj9.σ i = conjs i := rfl

/-! ### The inequality of the means -/

/-- **The inequality of the means**: `9⁹·Nm² ≤ T⁹`. Read with real numbers: the product of the
squares of the nine conjugates is at most the ninth power of their mean. Here: the nine
conjugates of `x²` are squares, so twice `(their sum)⁹ − 9⁹·(their product)` is a sum of squares
(`Fermat.Kummer.isSumSq_amgm_nine`); it is a whole number, and a whole number that is a sum of
squares is not negative. -/
theorem amgm (x : R9) : 9 ^ 9 * Nm x ^ 2 ≤ T x ^ 9 := by
  have h0 : IsSumSq (x * x) := .mul_self x
  have h1 := Fermat.Kummer.isSumSq_map sh h0
  have h2 := Fermat.Kummer.isSumSq_map sh h1
  have h3 := Fermat.Kummer.isSumSq_map sh h2
  have h4 := Fermat.Kummer.isSumSq_map sh h3
  have h5 := Fermat.Kummer.isSumSq_map sh h4
  have h6 := Fermat.Kummer.isSumSq_map sh h5
  have h7 := Fermat.Kummer.isSumSq_map sh h6
  have h8 := Fermat.Kummer.isSumSq_map sh h7
  have h := Fermat.Kummer.isSumSq_amgm_nine h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hp : x * x * sh (x * x) * sh (sh (x * x)) * sh (sh (sh (x * x))) *
      sh (sh (sh (sh (x * x)))) * sh (sh (sh (sh (sh (x * x))))) *
      sh (sh (sh (sh (sh (sh (x * x)))))) * sh (sh (sh (sh (sh (sh (sh (x * x))))))) *
      sh (sh (sh (sh (sh (sh (sh (sh (x * x)))))))) =
      ((Nm x ^ 2 : ℤ) : R9) := by
    have e := prodConj_eq_Nm (x * x)
    rw [Nm_mul] at e
    rw [pow_two]
    exact e
  have e : 2 * ((((T x : ℤ) : R9)) ^ 9 - 9 ^ 9 * ((Nm x ^ 2 : ℤ) : R9)) =
      ((2 * (T x ^ 9 - 9 ^ 9 * Nm x ^ 2) : ℤ) : R9) := by
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  rw [tr_sq, hp, e] at h
  have h9 := conj9.intCast_nonneg_of_isSumSq (by norm_num) h
  linarith

end Fermat.Nineteen.Nine

#print axioms Fermat.Nineteen.Nine.instCommRingR9
#print axioms Fermat.Nineteen.Nine.prodConj_eq_Nm
#print axioms Fermat.Nineteen.Nine.Nm_eq_nmf
#print axioms Fermat.Nineteen.Nine.Nm_eq_zero_iff
#print axioms Fermat.Nineteen.Nine.amgm
