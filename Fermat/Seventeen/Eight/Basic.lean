import Fermat.Kummer.AmGmEight
import Fermat.Kummer.Conjugations
import Fermat.Seventeen.Eight.Core

/-!
# Numbers with eight whole-number components (the real numbers at 17)

A number of this file is eight integers `(x0, x1, …, x7)`, read as

    x0·t₁ + x1·t₃ + x2·t₈ + x3·t₇ + x4·t₄ + x5·t₅ + x6·t₂ + x7·t₆,

where `t_k = ζ^k + ζ^(−k)` for a 17th root of unity `ζ`. Neither `ζ` nor any real or complex
number appears below: a number *is* the octuple, and the only thing taken from that reading is
the rule for multiplying two octuples. Everything here is built from whole numbers only: `ℤ`,
`ℕ` and the structure `R8`. No real numbers, no number fields, no polynomials.

It is the companion, for the exponent 17, of `Fermat/Thirteen/Six/Basic.lean` (six components,
exponent 13), and follows it section by section with the same names.

## The order of the eight basis numbers

The basis is ordered so that each basis number is the previous one with its index tripled
modulo 17, up to sign (`1 → 3 → 9 = −8 → 24 = 7 → 21 = 4 → 12 = −5 → 15 = −2 → 6 → 18 = 1`):

    e0 = t₁,  e1 = t₃,  e2 = t₈,  e3 = t₇,  e4 = t₄,  e5 = t₅,  e6 = t₂,  e7 = t₆.

Then the conjugation `ζ ↦ ζ³` is the cyclic shift
`sh (x0, …, x7) = (x7, x0, x1, x2, x3, x4, x5, x6)`.

## The rule of multiplication

It comes from `t_i·t_j = t_(i+j) + t_(i−j)`, with `t_k = t_(−k) = t_(17−k)`, `t₀ = 2` and
`t₁ + … + t₈ = −1`. So `2 = −2(t₁ + … + t₈)`: **the number one is the octuple of eight `−1`**,
and the whole number `n` is `(−n, …, −n)`. The eight formulas of the product are written by
`tools/gen_real_core.py 17` into `Fermat/Seventeen/Eight/Core.lean` (which imports nothing, so
that files of kernel computations can be checked without loading Mathlib), and the whole table
is checked inside Lean by `tk_mul` below.

Component 0 of `x·y` is `−2(x0y0 + x1y1 + x3y3 + x4y4 + x5y5 + x6y6 + x7y7) − x2y2` plus the
seven symmetric pairs `(0,6), (1,4), (1,6), (2,3), (3,7), (4,5), (5,7)`; the other components are
the same formula with all indices shifted (the conjugation is a shift).

## What is in this file

* The arithmetic of `R8`, with a `CommRing` instance in which every axiom is an identity between
  integer polynomials (`ring` on each of the eight components).
* The conjugation `sh`, a ring homomorphism with `sh⁸ = id` (`sh_eight`); its underlying
  function is `shf` of `Core.lean` (`sh_eq_shf`).
* The form `T x = 17·(x0² + … + x7²) − 2·(x0 + … + x7)²` (`T_eq`). It is never negative,
  vanishes only at zero, and is "the trace of the square": the eight conjugates of `x²` add up to
  `T x` (`tr_sq`).
* The norm `Nm x`, **defined without writing down a form of degree eight**: the product
  `prodConj x` of the eight conjugates of `x` is fixed by the shift, so its eight components are
  equal, and `Nm x` is minus the first of them: `prodConj x = Nm x` (`prodConj_eq_Nm`). The norm
  is multiplicative (`Nm_mul`), and `Nm (−x) = Nm x` (the degree is even). It is also the
  function `nmf` of `Core.lean`, which takes the product in three steps (`Nm_eq_nmf`).
* `Nm x = 0` only for `x = 0` (`Nm_eq_zero_iff`), by descent. **This is not the argument used for
  six components**: there 2 stays prime and an even norm forces even components; here 2 does not
  stay prime (classical, not proved here), and the descent uses the prime above 17 instead. The
  number `μ = 2 − t₁` has norm 17 (`Nm_μ`), its eighth power is 17 times a unit
  (`μ_pow_eight`), and `μ` divides a number exactly when 17 divides the sum of its components
  (`μ_dvd_iff`). The sum of the components of a product is twice the product of the sums,
  modulo 17 (`sumc_mul`); so a number of norm zero has a sum of components divisible by 17, is
  divisible by `μ`, and the quotient again has norm zero. Eight steps give a divisor 17, and
  dividing by 17 divides the trace form by `17²`. Hence no zero divisors.
* Units are the numbers of norm `±1` (`isUnit_iff_Nm`); a whole number divides an octuple
  exactly when it divides the eight components (`intCast_dvd_iff`).
* The eight conjugations as a `Fermat.Kummer.Conjugations R8 8` (`conj8`).
* **The inequality of the means** `8⁸·Nm² ≤ T⁸` (`amgm`): the eight conjugates of `x²` are
  squares, so by `Fermat.Kummer.isSumSq_amgm_eight` `(their sum)⁸ − 8⁸·(their product)` is a
  sum of squares; it is the whole number `T⁸ − 8⁸Nm²`, and a whole number that is a sum of
  squares is `≥ 0` (`Fermat.Kummer.Conjugations.intCast_nonneg_of_isSumSq`).

All of this is classical: in the usual language these are the integers of the real subfield of
the field of 17th roots of unity (the cyclic field of degree eight and conductor 17), with its
norm and its trace form; that 17 is the eighth power of a prime of norm 17 there, up to a unit,
is the usual statement that 17 is totally ramified.

## A note for proofs that use this file

Do not ask Lean to see by computation (`rfl`, or `exact` up to unfolding) that two products of
several numbers are equal when they are not written the same way: it then unfolds the rule of
multiplication, and for a product of eight factors (such as `prodConj`) it does not finish.
Rewrite to the same written form with `rw` or `simp only` (as in `conj8` below), or use `ring`
in `R8` with the factors as atoms; `r8` (components, then `ring`) is for identities with few
multiplications, and `decide +kernel` for identities between closed numbers.

A definition whose value is a product of six or more numbers needs
`set_option maxRecDepth 8000 in` in front of it (see `prodConj`); otherwise `rw` and `simp only`
with the name of the definition fail with "maximum recursion depth has been reached".
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Seventeen.Eight

@[simp] theorem zero_x0 : (0 : R8).x0 = 0 := rfl
@[simp] theorem zero_x1 : (0 : R8).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : R8).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : R8).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : R8).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : R8).x5 = 0 := rfl
@[simp] theorem zero_x6 : (0 : R8).x6 = 0 := rfl
@[simp] theorem zero_x7 : (0 : R8).x7 = 0 := rfl
@[simp] theorem one_x0 : (1 : R8).x0 = -1 := rfl
@[simp] theorem one_x1 : (1 : R8).x1 = -1 := rfl
@[simp] theorem one_x2 : (1 : R8).x2 = -1 := rfl
@[simp] theorem one_x3 : (1 : R8).x3 = -1 := rfl
@[simp] theorem one_x4 : (1 : R8).x4 = -1 := rfl
@[simp] theorem one_x5 : (1 : R8).x5 = -1 := rfl
@[simp] theorem one_x6 : (1 : R8).x6 = -1 := rfl
@[simp] theorem one_x7 : (1 : R8).x7 = -1 := rfl
@[simp] theorem add_x0 (x y : R8) : (x + y).x0 = x.x0 + y.x0 := rfl
@[simp] theorem add_x1 (x y : R8) : (x + y).x1 = x.x1 + y.x1 := rfl
@[simp] theorem add_x2 (x y : R8) : (x + y).x2 = x.x2 + y.x2 := rfl
@[simp] theorem add_x3 (x y : R8) : (x + y).x3 = x.x3 + y.x3 := rfl
@[simp] theorem add_x4 (x y : R8) : (x + y).x4 = x.x4 + y.x4 := rfl
@[simp] theorem add_x5 (x y : R8) : (x + y).x5 = x.x5 + y.x5 := rfl
@[simp] theorem add_x6 (x y : R8) : (x + y).x6 = x.x6 + y.x6 := rfl
@[simp] theorem add_x7 (x y : R8) : (x + y).x7 = x.x7 + y.x7 := rfl
@[simp] theorem neg_x0 (x : R8) : (-x).x0 = -x.x0 := rfl
@[simp] theorem neg_x1 (x : R8) : (-x).x1 = -x.x1 := rfl
@[simp] theorem neg_x2 (x : R8) : (-x).x2 = -x.x2 := rfl
@[simp] theorem neg_x3 (x : R8) : (-x).x3 = -x.x3 := rfl
@[simp] theorem neg_x4 (x : R8) : (-x).x4 = -x.x4 := rfl
@[simp] theorem neg_x5 (x : R8) : (-x).x5 = -x.x5 := rfl
@[simp] theorem neg_x6 (x : R8) : (-x).x6 = -x.x6 := rfl
@[simp] theorem neg_x7 (x : R8) : (-x).x7 = -x.x7 := rfl
@[simp] theorem sub_x0 (x y : R8) : (x - y).x0 = x.x0 - y.x0 := rfl
@[simp] theorem sub_x1 (x y : R8) : (x - y).x1 = x.x1 - y.x1 := rfl
@[simp] theorem sub_x2 (x y : R8) : (x - y).x2 = x.x2 - y.x2 := rfl
@[simp] theorem sub_x3 (x y : R8) : (x - y).x3 = x.x3 - y.x3 := rfl
@[simp] theorem sub_x4 (x y : R8) : (x - y).x4 = x.x4 - y.x4 := rfl
@[simp] theorem sub_x5 (x y : R8) : (x - y).x5 = x.x5 - y.x5 := rfl
@[simp] theorem sub_x6 (x y : R8) : (x - y).x6 = x.x6 - y.x6 := rfl
@[simp] theorem sub_x7 (x y : R8) : (x - y).x7 = x.x7 - y.x7 := rfl
@[simp] theorem mul_x0 (x y : R8) :
    (x * y).x0 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - x.x2 * y.x2 - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) - 2 * (x.x6 * y.x6) - 2 * (x.x7 * y.x7) +
      (x.x0 * y.x6 + x.x6 * y.x0) + (x.x1 * y.x4 + x.x4 * y.x1) + (x.x1 * y.x6 + x.x6 * y.x1) +
      (x.x2 * y.x3 + x.x3 * y.x2) + (x.x3 * y.x7 + x.x7 * y.x3) + (x.x4 * y.x5 + x.x5 * y.x4) +
      (x.x5 * y.x7 + x.x7 * y.x5) := rfl
@[simp] theorem mul_x1 (x y : R8) :
    (x * y).x1 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - x.x3 * y.x3 -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) - 2 * (x.x6 * y.x6) - 2 * (x.x7 * y.x7) +
      (x.x0 * y.x4 + x.x4 * y.x0) + (x.x0 * y.x6 + x.x6 * y.x0) + (x.x1 * y.x7 + x.x7 * y.x1) +
      (x.x2 * y.x5 + x.x5 * y.x2) + (x.x2 * y.x7 + x.x7 * y.x2) + (x.x3 * y.x4 + x.x4 * y.x3) +
      (x.x5 * y.x6 + x.x6 * y.x5) := rfl
@[simp] theorem mul_x2 (x y : R8) :
    (x * y).x2 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      x.x4 * y.x4 - 2 * (x.x5 * y.x5) - 2 * (x.x6 * y.x6) - 2 * (x.x7 * y.x7) +
      (x.x0 * y.x2 + x.x2 * y.x0) + (x.x0 * y.x3 + x.x3 * y.x0) + (x.x1 * y.x5 + x.x5 * y.x1) +
      (x.x1 * y.x7 + x.x7 * y.x1) + (x.x3 * y.x6 + x.x6 * y.x3) + (x.x4 * y.x5 + x.x5 * y.x4) +
      (x.x6 * y.x7 + x.x7 * y.x6) := rfl
@[simp] theorem mul_x3 (x y : R8) :
    (x * y).x3 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - x.x5 * y.x5 - 2 * (x.x6 * y.x6) - 2 * (x.x7 * y.x7) +
      (x.x0 * y.x2 + x.x2 * y.x0) + (x.x0 * y.x7 + x.x7 * y.x0) + (x.x1 * y.x3 + x.x3 * y.x1) +
      (x.x1 * y.x4 + x.x4 * y.x1) + (x.x2 * y.x6 + x.x6 * y.x2) + (x.x4 * y.x7 + x.x7 * y.x4) +
      (x.x5 * y.x6 + x.x6 * y.x5) := rfl
@[simp] theorem mul_x4 (x y : R8) :
    (x * y).x4 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) - x.x6 * y.x6 - 2 * (x.x7 * y.x7) +
      (x.x0 * y.x1 + x.x1 * y.x0) + (x.x0 * y.x5 + x.x5 * y.x0) + (x.x1 * y.x3 + x.x3 * y.x1) +
      (x.x2 * y.x4 + x.x4 * y.x2) + (x.x2 * y.x5 + x.x5 * y.x2) + (x.x3 * y.x7 + x.x7 * y.x3) +
      (x.x6 * y.x7 + x.x7 * y.x6) := rfl
@[simp] theorem mul_x5 (x y : R8) :
    (x * y).x5 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) - 2 * (x.x6 * y.x6) - x.x7 * y.x7 +
      (x.x0 * y.x4 + x.x4 * y.x0) + (x.x0 * y.x7 + x.x7 * y.x0) + (x.x1 * y.x2 + x.x2 * y.x1) +
      (x.x1 * y.x6 + x.x6 * y.x1) + (x.x2 * y.x4 + x.x4 * y.x2) + (x.x3 * y.x5 + x.x5 * y.x3) +
      (x.x3 * y.x6 + x.x6 * y.x3) := rfl
@[simp] theorem mul_x6 (x y : R8) :
    (x * y).x6 = -(x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) - 2 * (x.x6 * y.x6) - 2 * (x.x7 * y.x7) +
      (x.x0 * y.x1 + x.x1 * y.x0) + (x.x1 * y.x5 + x.x5 * y.x1) + (x.x2 * y.x3 + x.x3 * y.x2) +
      (x.x2 * y.x7 + x.x7 * y.x2) + (x.x3 * y.x5 + x.x5 * y.x3) + (x.x4 * y.x6 + x.x6 * y.x4) +
      (x.x4 * y.x7 + x.x7 * y.x4) := rfl
@[simp] theorem mul_x7 (x y : R8) :
    (x * y).x7 = -2 * (x.x0 * y.x0) - x.x1 * y.x1 - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) - 2 * (x.x6 * y.x6) - 2 * (x.x7 * y.x7) +
      (x.x0 * y.x3 + x.x3 * y.x0) + (x.x0 * y.x5 + x.x5 * y.x0) + (x.x1 * y.x2 + x.x2 * y.x1) +
      (x.x2 * y.x6 + x.x6 * y.x2) + (x.x3 * y.x4 + x.x4 * y.x3) + (x.x4 * y.x6 + x.x6 * y.x4) +
      (x.x5 * y.x7 + x.x7 * y.x5) := rfl
@[simp] theorem natCast_x0 (n : ℕ) : (n : R8).x0 = -(n : ℤ) := rfl
@[simp] theorem natCast_x1 (n : ℕ) : (n : R8).x1 = -(n : ℤ) := rfl
@[simp] theorem natCast_x2 (n : ℕ) : (n : R8).x2 = -(n : ℤ) := rfl
@[simp] theorem natCast_x3 (n : ℕ) : (n : R8).x3 = -(n : ℤ) := rfl
@[simp] theorem natCast_x4 (n : ℕ) : (n : R8).x4 = -(n : ℤ) := rfl
@[simp] theorem natCast_x5 (n : ℕ) : (n : R8).x5 = -(n : ℤ) := rfl
@[simp] theorem natCast_x6 (n : ℕ) : (n : R8).x6 = -(n : ℤ) := rfl
@[simp] theorem natCast_x7 (n : ℕ) : (n : R8).x7 = -(n : ℤ) := rfl
@[simp] theorem intCast_x0 (n : ℤ) : (n : R8).x0 = -n := rfl
@[simp] theorem intCast_x1 (n : ℤ) : (n : R8).x1 = -n := rfl
@[simp] theorem intCast_x2 (n : ℤ) : (n : R8).x2 = -n := rfl
@[simp] theorem intCast_x3 (n : ℤ) : (n : R8).x3 = -n := rfl
@[simp] theorem intCast_x4 (n : ℤ) : (n : R8).x4 = -n := rfl
@[simp] theorem intCast_x5 (n : ℤ) : (n : R8).x5 = -n := rfl
@[simp] theorem intCast_x6 (n : ℤ) : (n : R8).x6 = -n := rfl
@[simp] theorem intCast_x7 (n : ℤ) : (n : R8).x7 = -n := rfl

/-- Reduce an identity between numbers to eight identities between integers. -/
macro "r8_ext" : tactic =>
  `(tactic| (ext <;>
    simp only [zero_x0, zero_x1, zero_x2, zero_x3, zero_x4, zero_x5, zero_x6, zero_x7, one_x0,
      one_x1, one_x2, one_x3, one_x4, one_x5, one_x6, one_x7, add_x0, add_x1, add_x2, add_x3,
      add_x4, add_x5, add_x6, add_x7, neg_x0, neg_x1, neg_x2, neg_x3, neg_x4, neg_x5, neg_x6,
      neg_x7, sub_x0, sub_x1, sub_x2, sub_x3, sub_x4, sub_x5, sub_x6, sub_x7, mul_x0, mul_x1,
      mul_x2, mul_x3, mul_x4, mul_x5, mul_x6, mul_x7, natCast_x0, natCast_x1, natCast_x2,
      natCast_x3, natCast_x4, natCast_x5, natCast_x6, natCast_x7, intCast_x0, intCast_x1,
      intCast_x2, intCast_x3, intCast_x4, intCast_x5, intCast_x6, intCast_x7]))

/-- The product is associative: eight identities between integer polynomials in 24 variables.
It is stated before the instance so that it is checked as a declaration of its own (inside the
instance, together with the other axioms, it runs out of the default time limit). -/
private theorem mul_assoc_aux (x y z : R8) : x * y * z = x * (y * z) := by r8_ext <;> ring

instance : CommRing R8 where
  add_assoc x y z := by r8_ext <;> ring
  zero_add x := by r8_ext <;> ring
  add_zero x := by r8_ext <;> ring
  add_comm x y := by r8_ext <;> ring
  neg_add_cancel x := by r8_ext <;> ring
  sub_eq_add_neg x y := by r8_ext <;> ring
  left_distrib x y z := by r8_ext <;> ring
  right_distrib x y z := by r8_ext <;> ring
  zero_mul x := by r8_ext <;> ring
  mul_zero x := by r8_ext <;> ring
  mul_assoc := mul_assoc_aux
  one_mul x := by r8_ext <;> ring
  mul_one x := by r8_ext <;> ring
  mul_comm x y := by r8_ext <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := rfl
  natCast_succ n := by r8_ext <;> push_cast <;> ring
  intCast_ofNat n := rfl
  intCast_negSucc n := rfl

-- stated with `ofNat(n)`, so that `simp only` finds them for the numerals `2`, `17`, …
@[simp] theorem ofNat_x0 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R8).x0 = -ofNat(n) := rfl
@[simp] theorem ofNat_x1 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R8).x1 = -ofNat(n) := rfl
@[simp] theorem ofNat_x2 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R8).x2 = -ofNat(n) := rfl
@[simp] theorem ofNat_x3 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R8).x3 = -ofNat(n) := rfl
@[simp] theorem ofNat_x4 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R8).x4 = -ofNat(n) := rfl
@[simp] theorem ofNat_x5 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R8).x5 = -ofNat(n) := rfl
@[simp] theorem ofNat_x6 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R8).x6 = -ofNat(n) := rfl
@[simp] theorem ofNat_x7 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R8).x7 = -ofNat(n) := rfl

/-- Reduce an identity between numbers to eight identities between integers, unfolding numerals
and powers as well, and prove them by `ring`. -/
macro "r8" : tactic =>
  `(tactic| (ext <;>
    simp only [pow_succ, pow_zero, zero_x0, zero_x1, zero_x2, zero_x3, zero_x4, zero_x5, zero_x6,
      zero_x7, one_x0, one_x1, one_x2, one_x3, one_x4, one_x5, one_x6, one_x7, add_x0, add_x1,
      add_x2, add_x3, add_x4, add_x5, add_x6, add_x7, neg_x0, neg_x1, neg_x2, neg_x3, neg_x4,
      neg_x5, neg_x6, neg_x7, sub_x0, sub_x1, sub_x2, sub_x3, sub_x4, sub_x5, sub_x6, sub_x7,
      mul_x0, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5, mul_x6, mul_x7, natCast_x0, natCast_x1,
      natCast_x2, natCast_x3, natCast_x4, natCast_x5, natCast_x6, natCast_x7, intCast_x0,
      intCast_x1, intCast_x2, intCast_x3, intCast_x4, intCast_x5, intCast_x6, intCast_x7, ofNat_x0,
      ofNat_x1, ofNat_x2, ofNat_x3, ofNat_x4, ofNat_x5, ofNat_x6, ofNat_x7] <;> ring))

/-- **Multiplying by a whole number multiplies the eight components.** (The whole number `m` is
the octuple `(−m, …, −m)`, so this is a statement about the rule of multiplication.) -/
theorem intCast_mul (m : ℤ) (x : R8) :
    (m : R8) * x = ⟨m * x.x0, m * x.x1, m * x.x2, m * x.x3, m * x.x4, m * x.x5, m * x.x6, m * x.x7⟩
      := by r8

@[simp] theorem intCast_mul_x0 (m : ℤ) (x : R8) : ((m : R8) * x).x0 = m * x.x0 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x1 (m : ℤ) (x : R8) : ((m : R8) * x).x1 = m * x.x1 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x2 (m : ℤ) (x : R8) : ((m : R8) * x).x2 = m * x.x2 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x3 (m : ℤ) (x : R8) : ((m : R8) * x).x3 = m * x.x3 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x4 (m : ℤ) (x : R8) : ((m : R8) * x).x4 = m * x.x4 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x5 (m : ℤ) (x : R8) : ((m : R8) * x).x5 = m * x.x5 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x6 (m : ℤ) (x : R8) : ((m : R8) * x).x6 = m * x.x6 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x7 (m : ℤ) (x : R8) : ((m : R8) * x).x7 = m * x.x7 := by
  rw [intCast_mul]

/-- Different whole numbers are different octuples. -/
instance : CharZero R8 where
  cast_injective m n h := by
    have := congrArg R8.x0 h
    simp only [natCast_x0] at this
    omega

theorem intCast_injective : Function.Injective (Int.cast : ℤ → R8) := by
  intro m n h
  have := congrArg R8.x0 h
  simp only [intCast_x0] at this
  omega

/-- A whole number divides a number exactly when it divides each component. -/
theorem intCast_dvd_iff (m : ℤ) (x : R8) :
    (m : R8) ∣ x ↔
      m ∣ x.x0 ∧ m ∣ x.x1 ∧ m ∣ x.x2 ∧ m ∣ x.x3 ∧ m ∣ x.x4 ∧ m ∣ x.x5 ∧ m ∣ x.x6 ∧ m ∣ x.x7 := by
  constructor
  · rintro ⟨y, rfl⟩
    simp only [intCast_mul_x0, intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4,
      intCast_mul_x5, intCast_mul_x6, intCast_mul_x7]
    exact ⟨⟨y.x0, rfl⟩, ⟨y.x1, rfl⟩, ⟨y.x2, rfl⟩, ⟨y.x3, rfl⟩, ⟨y.x4, rfl⟩, ⟨y.x5, rfl⟩,
      ⟨y.x6, rfl⟩, ⟨y.x7, rfl⟩⟩
  · rintro ⟨⟨a0, h0⟩, ⟨a1, h1⟩, ⟨a2, h2⟩, ⟨a3, h3⟩, ⟨a4, h4⟩, ⟨a5, h5⟩, ⟨a6, h6⟩, ⟨a7, h7⟩⟩
    refine ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, ?_⟩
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

theorem seventeen_dvd_iff (x : R8) :
    (17 : R8) ∣ x ↔ (17 : ℤ) ∣ x.x0 ∧ (17 : ℤ) ∣ x.x1 ∧ (17 : ℤ) ∣ x.x2 ∧ (17 : ℤ) ∣ x.x3 ∧
      (17 : ℤ) ∣ x.x4 ∧ (17 : ℤ) ∣ x.x5 ∧ (17 : ℤ) ∣ x.x6 ∧ (17 : ℤ) ∣ x.x7 := by
  have h := intCast_dvd_iff 17 x
  rwa [Int.cast_ofNat] at h

/-! ### The special numbers -/

/-- `t₁ = ζ + ζ⁻¹`, the basis number `e0`. -/
abbrev t1 : R8 := e0
/-- `t₃ = ζ³ + ζ⁻³`, the basis number `e1`. -/
abbrev t3 : R8 := e1
/-- `t₈ = ζ⁸ + ζ⁻⁸`, the basis number `e2`. -/
abbrev t8 : R8 := e2
/-- `t₇ = ζ⁷ + ζ⁻⁷`, the basis number `e3`. -/
abbrev t7 : R8 := e3
/-- `t₄ = ζ⁴ + ζ⁻⁴`, the basis number `e4`. -/
abbrev t4 : R8 := e4
/-- `t₅ = ζ⁵ + ζ⁻⁵`, the basis number `e5`. -/
abbrev t5 : R8 := e5
/-- `t₂ = ζ² + ζ⁻²`, the basis number `e6`. -/
abbrev t2 : R8 := e6
/-- `t₆ = ζ⁶ + ζ⁻⁶`, the basis number `e7`. -/
abbrev t6 : R8 := e7

/-- `t_k` for `k` modulo 17: `t₀ = 2` and `t_k = t_(17−k)`. -/
def tk : Fin 17 → R8 :=
  ![2, t1, t2, t3, t4, t5, t6, t7, t8, t8, t7, t6, t5, t4, t3, t2, t1]

/-- **The whole table of multiplication, checked**: `t_i · t_j = t_(i+j) + t_(i−j)` for all
indices modulo 17 (289 products). -/
theorem tk_mul : ∀ i j : Fin 17, tk i * tk j = tk (i + j) + tk (i - j) := by decide +kernel

theorem tk_neg : ∀ i : Fin 17, tk (-i) = tk i := by decide +kernel

theorem t1_sq : t1 * t1 = t2 + 2 := by decide
theorem t1_mul_t2 : t1 * t2 = t3 + t1 := by decide
theorem t8_sq : t8 * t8 = t1 + 2 := by decide
theorem t_sum : t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 = -1 := by decide

/-- Every number is `x0·e0 + x1·e1 + … + x7·e7`. -/
theorem eq_components (x : R8) :
    x = (x.x0 : R8) * e0 + (x.x1 : R8) * e1 + (x.x2 : R8) * e2 + (x.x3 : R8) * e3 +
      (x.x4 : R8) * e4 + (x.x5 : R8) * e5 + (x.x6 : R8) * e6 + (x.x7 : R8) * e7 := by
  simp only [e0, e1, e2, e3, e4, e5, e6, e7]; r8

/-! ### The conjugation -/

@[simp] theorem shf_x0 (x : R8) : (shf x).x0 = x.x7 := rfl
@[simp] theorem shf_x1 (x : R8) : (shf x).x1 = x.x0 := rfl
@[simp] theorem shf_x2 (x : R8) : (shf x).x2 = x.x1 := rfl
@[simp] theorem shf_x3 (x : R8) : (shf x).x3 = x.x2 := rfl
@[simp] theorem shf_x4 (x : R8) : (shf x).x4 = x.x3 := rfl
@[simp] theorem shf_x5 (x : R8) : (shf x).x5 = x.x4 := rfl
@[simp] theorem shf_x6 (x : R8) : (shf x).x6 = x.x5 := rfl
@[simp] theorem shf_x7 (x : R8) : (shf x).x7 = x.x6 := rfl

/-- The conjugation `ζ ↦ ζ³`: the cyclic shift
`(x0, …, x7) ↦ (x7, x0, x1, x2, x3, x4, x5, x6)`. Its underlying function is `shf` of
`Core.lean`. -/
def sh : R8 →+* R8 where
  toFun := shf
  map_one' := by decide
  map_zero' := by decide
  map_add' x y := by ext <;> simp only [shf_x0, shf_x1, shf_x2, shf_x3, shf_x4, shf_x5, shf_x6,
    shf_x7, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, add_x6, add_x7]
  map_mul' x y := by ext <;> simp only [shf_x0, shf_x1, shf_x2, shf_x3, shf_x4, shf_x5, shf_x6,
    shf_x7, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5, mul_x6, mul_x7] <;> ring

theorem sh_eq_shf (x : R8) : sh x = shf x := rfl

@[simp] theorem sh_x0 (x : R8) : (sh x).x0 = x.x7 := rfl
@[simp] theorem sh_x1 (x : R8) : (sh x).x1 = x.x0 := rfl
@[simp] theorem sh_x2 (x : R8) : (sh x).x2 = x.x1 := rfl
@[simp] theorem sh_x3 (x : R8) : (sh x).x3 = x.x2 := rfl
@[simp] theorem sh_x4 (x : R8) : (sh x).x4 = x.x3 := rfl
@[simp] theorem sh_x5 (x : R8) : (sh x).x5 = x.x4 := rfl
@[simp] theorem sh_x6 (x : R8) : (sh x).x6 = x.x5 := rfl
@[simp] theorem sh_x7 (x : R8) : (sh x).x7 = x.x6 := rfl

theorem sh_e0 : sh e0 = e1 := by decide
theorem sh_e1 : sh e1 = e2 := by decide
theorem sh_e2 : sh e2 = e3 := by decide
theorem sh_e3 : sh e3 = e4 := by decide
theorem sh_e4 : sh e4 = e5 := by decide
theorem sh_e5 : sh e5 = e6 := by decide
theorem sh_e6 : sh e6 = e7 := by decide
theorem sh_e7 : sh e7 = e0 := by decide

/-- The conjugation triples the index: it takes `t_k` to `t_(3k)`. -/
theorem sh_tk : ∀ k : Fin 17, sh (tk k) = tk (3 * k) := by decide +kernel

/-- Eight shifts are the identity. -/
theorem sh_eight (x : R8) : sh (sh (sh (sh (sh (sh (sh (sh x))))))) = x := rfl

theorem sh_intCast (n : ℤ) : sh (n : R8) = n := map_intCast sh n

theorem sh_injective : Function.Injective sh := by
  intro x y h
  have := congrArg (fun z => sh (sh (sh (sh (sh (sh (sh z))))))) h
  simpa only [sh_eight] using this

/-- A number fixed by the shift is a whole number: its eight components are equal. -/
theorem eq_intCast_of_sh_eq {z : R8} (h : sh z = z) : z = ((-z.x0 : ℤ) : R8) := by
  have h1 := congrArg R8.x1 h
  have h2 := congrArg R8.x2 h
  have h3 := congrArg R8.x3 h
  have h4 := congrArg R8.x4 h
  have h5 := congrArg R8.x5 h
  have h6 := congrArg R8.x6 h
  have h7 := congrArg R8.x7 h
  simp only [sh_x1, sh_x2, sh_x3, sh_x4, sh_x5, sh_x6, sh_x7] at h1 h2 h3 h4 h5 h6 h7
  ext <;> simp only [intCast_x0, intCast_x1, intCast_x2, intCast_x3, intCast_x4, intCast_x5,
    intCast_x6, intCast_x7] <;> omega

/-! ### The trace form -/

/-- The trace form of `Core.lean` (the sum of the squares of the eight conjugates, as a form in
the components), written with squares. -/
theorem T_eq (x : R8) :
    T x = 17 * (x.x0 ^ 2 + x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 + x.x4 ^ 2 + x.x5 ^ 2 + x.x6 ^ 2 +
        x.x7 ^ 2) - 2 * (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7) ^ 2 := by
  simp only [T]; ring

/-- The trace form as a sum of squares. -/
theorem T_eq_sumSq (x : R8) :
    T x = x.x0 ^ 2 + x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 + x.x4 ^ 2 + x.x5 ^ 2 + x.x6 ^ 2 + x.x7 ^ 2 +
      2 * ((x.x0 - x.x1) ^ 2 + (x.x0 - x.x2) ^ 2 + (x.x0 - x.x3) ^ 2 + (x.x0 - x.x4) ^ 2 +
        (x.x0 - x.x5) ^ 2 + (x.x0 - x.x6) ^ 2 + (x.x0 - x.x7) ^ 2 + (x.x1 - x.x2) ^ 2 +
        (x.x1 - x.x3) ^ 2 + (x.x1 - x.x4) ^ 2 + (x.x1 - x.x5) ^ 2 + (x.x1 - x.x6) ^ 2 +
        (x.x1 - x.x7) ^ 2 + (x.x2 - x.x3) ^ 2 + (x.x2 - x.x4) ^ 2 + (x.x2 - x.x5) ^ 2 +
        (x.x2 - x.x6) ^ 2 + (x.x2 - x.x7) ^ 2 + (x.x3 - x.x4) ^ 2 + (x.x3 - x.x5) ^ 2 +
        (x.x3 - x.x6) ^ 2 + (x.x3 - x.x7) ^ 2 + (x.x4 - x.x5) ^ 2 + (x.x4 - x.x6) ^ 2 +
        (x.x4 - x.x7) ^ 2 + (x.x5 - x.x6) ^ 2 + (x.x5 - x.x7) ^ 2 + (x.x6 - x.x7) ^ 2) := by
  simp only [T]; ring

theorem T_nonneg (x : R8) : 0 ≤ T x := by
  rw [T_eq_sumSq]; positivity

theorem T_zero : T 0 = 0 := by decide
theorem T_one : T 1 = 8 := by decide

/-- The trace form vanishes only at zero. -/
theorem T_eq_zero_iff (x : R8) : T x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [T_eq_sumSq] at h
    have hD : 0 ≤ (x.x0 - x.x1) ^ 2 + (x.x0 - x.x2) ^ 2 + (x.x0 - x.x3) ^ 2 + (x.x0 - x.x4) ^ 2 +
        (x.x0 - x.x5) ^ 2 + (x.x0 - x.x6) ^ 2 + (x.x0 - x.x7) ^ 2 + (x.x1 - x.x2) ^ 2 +
        (x.x1 - x.x3) ^ 2 + (x.x1 - x.x4) ^ 2 + (x.x1 - x.x5) ^ 2 + (x.x1 - x.x6) ^ 2 +
        (x.x1 - x.x7) ^ 2 + (x.x2 - x.x3) ^ 2 + (x.x2 - x.x4) ^ 2 + (x.x2 - x.x5) ^ 2 +
        (x.x2 - x.x6) ^ 2 + (x.x2 - x.x7) ^ 2 + (x.x3 - x.x4) ^ 2 + (x.x3 - x.x5) ^ 2 +
        (x.x3 - x.x6) ^ 2 + (x.x3 - x.x7) ^ 2 + (x.x4 - x.x5) ^ 2 + (x.x4 - x.x6) ^ 2 +
        (x.x4 - x.x7) ^ 2 + (x.x5 - x.x6) ^ 2 + (x.x5 - x.x7) ^ 2 + (x.x6 - x.x7) ^ 2 := by
      positivity
    have h0 := sq_nonneg x.x0
    have h1 := sq_nonneg x.x1
    have h2 := sq_nonneg x.x2
    have h3 := sq_nonneg x.x3
    have h4 := sq_nonneg x.x4
    have h5 := sq_nonneg x.x5
    have h6 := sq_nonneg x.x6
    have h7 := sq_nonneg x.x7
    have e0 : x.x0 ^ 2 = 0 := by linarith
    have e1 : x.x1 ^ 2 = 0 := by linarith
    have e2 : x.x2 ^ 2 = 0 := by linarith
    have e3 : x.x3 ^ 2 = 0 := by linarith
    have e4 : x.x4 ^ 2 = 0 := by linarith
    have e5 : x.x5 ^ 2 = 0 := by linarith
    have e6 : x.x6 ^ 2 = 0 := by linarith
    have e7 : x.x7 ^ 2 = 0 := by linarith
    ext
    · exact pow_eq_zero_iff two_ne_zero |>.mp e0
    · exact pow_eq_zero_iff two_ne_zero |>.mp e1
    · exact pow_eq_zero_iff two_ne_zero |>.mp e2
    · exact pow_eq_zero_iff two_ne_zero |>.mp e3
    · exact pow_eq_zero_iff two_ne_zero |>.mp e4
    · exact pow_eq_zero_iff two_ne_zero |>.mp e5
    · exact pow_eq_zero_iff two_ne_zero |>.mp e6
    · exact pow_eq_zero_iff two_ne_zero |>.mp e7
  · rintro rfl
    exact T_zero

theorem T_pos {x : R8} (hx : x ≠ 0) : 0 < T x :=
  lt_of_le_of_ne (T_nonneg x) (fun h => hx ((T_eq_zero_iff x).mp h.symm))

theorem T_sh (x : R8) : T (sh x) = T x := by
  simp only [T, sh_x0, sh_x1, sh_x2, sh_x3, sh_x4, sh_x5, sh_x6, sh_x7]; ring

theorem T_neg (x : R8) : T (-x) = T x := by
  simp only [T, neg_x0, neg_x1, neg_x2, neg_x3, neg_x4, neg_x5, neg_x6, neg_x7]; ring

theorem T_intCast (n : ℤ) : T (n : R8) = 8 * n ^ 2 := by
  simp only [T, intCast_x0, intCast_x1, intCast_x2, intCast_x3, intCast_x4, intCast_x5, intCast_x6,
    intCast_x7]; ring

theorem T_intCast_mul (m : ℤ) (x : R8) : T ((m : R8) * x) = m ^ 2 * T x := by
  simp only [T, intCast_mul_x0, intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4,
    intCast_mul_x5, intCast_mul_x6, intCast_mul_x7]
  ring

/-- **The form `T` is the trace of the square**: the eight conjugates of `x²` add up to `T x`. -/
theorem tr_sq (x : R8) :
    x * x + sh (x * x) + sh (sh (x * x)) + sh (sh (sh (x * x))) + sh (sh (sh (sh (x * x)))) +
      sh (sh (sh (sh (sh (x * x))))) + sh (sh (sh (sh (sh (sh (x * x)))))) +
      sh (sh (sh (sh (sh (sh (sh (x * x))))))) = ((T x : ℤ) : R8) := by
  ext <;> simp only [T, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, add_x6, add_x7, sh_x0,
    sh_x1, sh_x2, sh_x3, sh_x4, sh_x5, sh_x6, sh_x7, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5,
    mul_x6, mul_x7, intCast_x0, intCast_x1, intCast_x2, intCast_x3, intCast_x4, intCast_x5,
    intCast_x6, intCast_x7] <;> ring

/-! ### The norm -/

-- `maxRecDepth`: when Lean prepares the unfolding lemma of a definition (for `rw [prodConj]`,
-- `simp only [prodConj]`) it compares the two sides with the rule of multiplication unfolded;
-- for a product of six or more numbers that is nested deeper than the default limit allows
set_option maxRecDepth 8000 in
/-- The product of the eight conjugates of a number. -/
def prodConj (x : R8) : R8 :=
  x * sh x * sh (sh x) * sh (sh (sh x)) * sh (sh (sh (sh x))) * sh (sh (sh (sh (sh x)))) *
    sh (sh (sh (sh (sh (sh x))))) * sh (sh (sh (sh (sh (sh (sh x))))))

theorem prodConj_mul (x y : R8) : prodConj (x * y) = prodConj x * prodConj y := by
  simp only [prodConj, map_mul]; ring

theorem prodConj_sh (x : R8) : prodConj (sh x) = prodConj x := by
  simp only [prodConj, sh_eight]; ring

theorem prodConj_neg (x : R8) : prodConj (-x) = prodConj x := by
  simp only [prodConj, map_neg]; ring

/-- The product of the eight conjugates is fixed by the conjugation. -/
theorem sh_prodConj (x : R8) : sh (prodConj x) = prodConj x := by
  simp only [prodConj, map_mul, sh_eight]; ring

/-- The norm: the product of the eight conjugates, which is a whole number. No form of degree
eight is written down: the product is fixed by the shift, so its eight components are equal, and
the norm is minus the first of them (the whole number `n` is the octuple of eight `−n`). -/
def Nm (x : R8) : ℤ := -(prodConj x).x0

/-- **The norm is the product of the eight conjugates.** -/
theorem prodConj_eq_Nm (x : R8) : prodConj x = ((Nm x : ℤ) : R8) :=
  eq_intCast_of_sh_eq (sh_prodConj x)

/-- **The norm is multiplicative.** -/
theorem Nm_mul (x y : R8) : Nm (x * y) = Nm x * Nm y := by
  apply intCast_injective
  rw [Int.cast_mul, ← prodConj_eq_Nm, ← prodConj_eq_Nm, ← prodConj_eq_Nm, prodConj_mul]

theorem Nm_zero : Nm 0 = 0 := by decide +kernel
theorem Nm_one : Nm 1 = 1 := by decide +kernel
theorem Nm_e0 : Nm e0 = 1 := by decide +kernel
theorem Nm_e1 : Nm e1 = 1 := by decide +kernel
theorem Nm_e2 : Nm e2 = 1 := by decide +kernel
theorem Nm_e3 : Nm e3 = 1 := by decide +kernel
theorem Nm_e4 : Nm e4 = 1 := by decide +kernel
theorem Nm_e5 : Nm e5 = 1 := by decide +kernel
theorem Nm_e6 : Nm e6 = 1 := by decide +kernel
theorem Nm_e7 : Nm e7 = 1 := by decide +kernel

theorem Nm_sh (x : R8) : Nm (sh x) = Nm x := by
  simp only [Nm, prodConj_sh]

/-- The norm has even degree: it does not change with the sign of its argument. -/
theorem Nm_neg (x : R8) : Nm (-x) = Nm x := by
  simp only [Nm, prodConj_neg]

theorem Nm_intCast (n : ℤ) : Nm (n : R8) = n ^ 8 := by
  apply intCast_injective
  rw [← prodConj_eq_Nm, Int.cast_pow]
  simp only [prodConj, sh_intCast]
  ring

theorem Nm_intCast_mul (m : ℤ) (x : R8) : Nm ((m : R8) * x) = m ^ 8 * Nm x := by
  rw [Nm_mul, Nm_intCast]

theorem Nm_pow (x : R8) (n : ℕ) : Nm (x ^ n) = Nm x ^ n := by
  induction n with
  | zero => simp [Nm_one]
  | succ n ih => rw [pow_succ, pow_succ, Nm_mul, ih]

theorem Nm_dvd {x y : R8} (h : x ∣ y) : Nm x ∣ Nm y := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨Nm z, Nm_mul x z⟩

set_option maxRecDepth 8000 in
/-- The product of the other seven conjugates: `x · adj x = Nm x`. -/
def adj (x : R8) : R8 :=
  sh x * sh (sh x) * sh (sh (sh x)) * sh (sh (sh (sh x))) * sh (sh (sh (sh (sh x)))) *
    sh (sh (sh (sh (sh (sh x))))) * sh (sh (sh (sh (sh (sh (sh x))))))

theorem mul_adj (x : R8) : x * adj x = ((Nm x : ℤ) : R8) := by
  rw [← prodConj_eq_Nm, prodConj, adj]; ring

theorem Nm_adj (x : R8) : Nm (adj x) = Nm x ^ 7 := by
  simp only [adj, Nm_mul, Nm_sh]; ring

/-- Congruent numbers have congruent products of conjugates. -/
theorem prodConj_sub_dvd (m : ℤ) {x y : R8} (h : (m : R8) ∣ x - y) :
    (m : R8) ∣ prodConj x - prodConj y := by
  have hs : ∀ {u v : R8}, (m : R8) ∣ u - v → (m : R8) ∣ sh u - sh v := by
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
  simp only [prodConj]
  exact dvd_mul_sub_mul (dvd_mul_sub_mul (dvd_mul_sub_mul (dvd_mul_sub_mul (dvd_mul_sub_mul
    (dvd_mul_sub_mul (dvd_mul_sub_mul h h1) h2) h3) h4) h5) h6) h7

/-- **Congruent numbers have congruent norms.** -/
theorem Nm_sub_dvd (m : ℤ) {x y : R8} (h : (m : R8) ∣ x - y) : m ∣ Nm x - Nm y := by
  have h1 := prodConj_sub_dvd m h
  rw [prodConj_eq_Nm, prodConj_eq_Nm, ← Int.cast_sub, intCast_dvd_iff] at h1
  have h2 := h1.1
  rw [intCast_x0] at h2
  exact (dvd_neg).mp h2

/-- The product of the eight conjugates, taken in three steps along the chain of subfields:
`y = x · sh⁴x` (fixed by `sh⁴`), `z = y · sh²y` (fixed by `sh²`), and `z · sh z`. -/
theorem prodConj_eq_tower (x : R8) :
    prodConj x =
      x * sh (sh (sh (sh x))) * sh (sh (x * sh (sh (sh (sh x))))) *
        sh (x * sh (sh (sh (sh x))) * sh (sh (x * sh (sh (sh (sh x)))))) := by
  simp only [prodConj, map_mul]; ring

/-- **The norm is the function `nmf` of `Core.lean`**, which computes it with three
multiplications (and three shifts) instead of seven. -/
theorem Nm_eq_nmf (x : R8) : Nm x = nmf x := by
  unfold nmf
  simp only [← sh_eq_shf]
  rw [Nm, prodConj_eq_tower]

/-! ### The norm vanishes only at zero

For six components the descent used the prime 2: an even norm forces even components. That is
not available here, because 2 does not stay prime in these numbers (classical, recalled and not
proved in this file: `2⁴ ≡ −1` modulo 17, so 2 is the product of two primes of degree four). The
descent goes through the prime above 17 instead: the number `μ = 2 − t₁` of norm 17, whose
eighth power is 17 times a unit. Modulo `μ` every basis number is 2, so a number is congruent to
twice the sum of its components, and `μ` divides it exactly when 17 divides that sum. -/

/-- `μ = 2 − t₁`: a number of norm 17. -/
def μ : R8 := ⟨-3, -2, -2, -2, -2, -2, -2, -2⟩

theorem μ_eq : μ = 2 - t1 := by decide

theorem Nm_μ : Nm μ = 17 := by decide +kernel

/-- The unit `μ⁸/17`. -/
def κ : R8 := ⟨-1430, -1014, -757, -758, -650, -790, -286, -750⟩

/-- The inverse of `κ`. -/
def κi : R8 :=
  ⟨-1220245, -10015459, -35830088, -33431515, -16402396, -23014309, -4716142, -28958242⟩

theorem κ_mul_κi : κ * κi = 1 := by decide +kernel

/-- **17 is the eighth power of `μ`, up to a unit** (17 is totally ramified). -/
theorem μ_pow_eight : μ ^ 8 = 17 * κ := by decide +kernel

theorem seventeen_eq : (17 : R8) = μ ^ 8 * κi := by
  rw [μ_pow_eight, mul_assoc, κ_mul_κi, mul_one]

theorem prime_seventeen : Prime (17 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

/-- The sum of the eight components. -/
def sumc (x : R8) : ℤ := x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7

theorem sumc_zero : sumc 0 = 0 := by decide

/-- The sum of the components of a product: twice the product of the sums, up to a multiple
of 17. -/
theorem sumc_mul (x y : R8) :
    sumc (x * y) = 2 * sumc x * sumc y -
      17 * (x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5 +
        x.x6 * y.x6 + x.x7 * y.x7) := by
  simp only [sumc, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5, mul_x6, mul_x7]
  ring

theorem sumc_sh (x : R8) : sumc (sh x) = sumc x := by
  simp only [sumc, sh_x0, sh_x1, sh_x2, sh_x3, sh_x4, sh_x5, sh_x6, sh_x7]
  ring

/-- Modulo 17, the sum of the components of a product is twice the product of the sums. -/
theorem sumc_mul_modEq (x y : R8) : sumc (x * y) ≡ 2 * sumc x * sumc y [ZMOD 17] := by
  rw [Int.modEq_iff_dvd, sumc_mul]
  exact ⟨x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5 +
    x.x6 * y.x6 + x.x7 * y.x7, by ring⟩

/-- One step of the product of the conjugates: multiplying by a number with the same sum of
components as `x`. -/
theorem sumc_mul_modEq_step {a x y : R8} {m : ℤ} (h : sumc a ≡ m [ZMOD 17])
    (hy : sumc y = sumc x) : sumc (a * y) ≡ 2 * m * sumc x [ZMOD 17] := by
  have h1 := sumc_mul_modEq a y
  rw [hy] at h1
  exact h1.trans ((h.mul_left 2).mul_right _)

/-- Modulo 17, the sum of the components of the product of the eight conjugates of `x` is
`2⁷` times the eighth power of the sum of the components of `x`. -/
theorem sumc_prodConj (x : R8) : sumc (prodConj x) ≡ 2 ^ 7 * sumc x ^ 8 [ZMOD 17] := by
  have s : ∀ y : R8, sumc y = sumc x → sumc (sh y) = sumc x := fun y h => (sumc_sh y).trans h
  have s1 := s x rfl
  have s2 := s _ s1
  have s3 := s _ s2
  have s4 := s _ s3
  have s5 := s _ s4
  have s6 := s _ s5
  have s7 := s _ s6
  have c := sumc_mul_modEq_step (sumc_mul_modEq_step (sumc_mul_modEq_step (sumc_mul_modEq_step
    (sumc_mul_modEq_step (sumc_mul_modEq_step (sumc_mul_modEq_step (Int.ModEq.refl (sumc x))
      s1) s2) s3) s4) s5) s6) s7
  have e : 2 ^ 7 * sumc x ^ 8 =
      2 * (2 * (2 * (2 * (2 * (2 * (2 * sumc x * sumc x) * sumc x) * sumc x) * sumc x) *
        sumc x) * sumc x) * sumc x := by
    ring
  rw [prodConj, e]
  exact c

/-! Every basis number is congruent to 2 modulo `μ`. The eight quotients `(e_i − 2)/μ` were
computed outside Lean (`experiments/path_x_real.py`); each identity is checked here. -/

theorem e0_sub_two : e0 - 2 = μ * ⟨1, 1, 1, 1, 1, 1, 1, 1⟩ := by decide
theorem e1_sub_two : e1 - 2 = μ * ⟨1, 3, 3, 3, 3, 3, 2, 3⟩ := by decide
theorem e2_sub_two : e2 - 2 = μ * ⟨1, 3, 8, 7, 4, 5, 2, 6⟩ := by decide
theorem e3_sub_two : e3 - 2 = μ * ⟨1, 3, 7, 7, 4, 5, 2, 6⟩ := by decide
theorem e4_sub_two : e4 - 2 = μ * ⟨1, 3, 4, 4, 4, 4, 2, 4⟩ := by decide
theorem e5_sub_two : e5 - 2 = μ * ⟨1, 3, 5, 5, 4, 5, 2, 5⟩ := by decide
theorem e6_sub_two : e6 - 2 = μ * ⟨1, 2, 2, 2, 2, 2, 2, 2⟩ := by decide
theorem e7_sub_two : e7 - 2 = μ * ⟨1, 3, 6, 6, 4, 5, 2, 6⟩ := by decide

/-- **Modulo `μ` every number is twice the sum of its components** (every basis number is
congruent to 2, because `t_k − 2` is `t₁ − 2` times a number). -/
theorem μ_dvd_sub (x : R8) : μ ∣ x - ((2 * sumc x : ℤ) : R8) := by
  have e : x - ((2 * sumc x : ℤ) : R8) =
      (x.x0 : R8) * (e0 - 2) + (x.x1 : R8) * (e1 - 2) + (x.x2 : R8) * (e2 - 2) +
        (x.x3 : R8) * (e3 - 2) + (x.x4 : R8) * (e4 - 2) + (x.x5 : R8) * (e5 - 2) +
        (x.x6 : R8) * (e6 - 2) + (x.x7 : R8) * (e7 - 2) := by
    simp only [sumc, e0, e1, e2, e3, e4, e5, e6, e7]; r8
  rw [e]
  have d0 : μ ∣ (x.x0 : R8) * (e0 - 2) := (Dvd.intro _ e0_sub_two.symm).mul_left _
  have d1 : μ ∣ (x.x1 : R8) * (e1 - 2) := (Dvd.intro _ e1_sub_two.symm).mul_left _
  have d2 : μ ∣ (x.x2 : R8) * (e2 - 2) := (Dvd.intro _ e2_sub_two.symm).mul_left _
  have d3 : μ ∣ (x.x3 : R8) * (e3 - 2) := (Dvd.intro _ e3_sub_two.symm).mul_left _
  have d4 : μ ∣ (x.x4 : R8) * (e4 - 2) := (Dvd.intro _ e4_sub_two.symm).mul_left _
  have d5 : μ ∣ (x.x5 : R8) * (e5 - 2) := (Dvd.intro _ e5_sub_two.symm).mul_left _
  have d6 : μ ∣ (x.x6 : R8) * (e6 - 2) := (Dvd.intro _ e6_sub_two.symm).mul_left _
  have d7 : μ ∣ (x.x7 : R8) * (e7 - 2) := (Dvd.intro _ e7_sub_two.symm).mul_left _
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add d0 d1) d2) d3) d4) d5) d6) d7

/-- `μ` divides a whole number exactly when 17 does. -/
theorem μ_dvd_intCast (m : ℤ) : μ ∣ (m : R8) ↔ (17 : ℤ) ∣ m := by
  constructor
  · intro h
    have h1 := Nm_dvd h
    rw [Nm_μ, Nm_intCast] at h1
    exact prime_seventeen.dvd_of_dvd_pow h1
  · rintro ⟨k, rfl⟩
    refine ⟨μ ^ 7 * κi * (k : R8), ?_⟩
    rw [Int.cast_mul, Int.cast_ofNat, seventeen_eq]
    ring

/-- **`μ` divides a number exactly when 17 divides the sum of its components.** -/
theorem μ_dvd_iff (x : R8) : μ ∣ x ↔ (17 : ℤ) ∣ sumc x := by
  rw [dvd_iff_dvd_of_dvd_sub (μ_dvd_sub x), μ_dvd_intCast]
  omega

/-- A number of norm zero is divisible by `μ`. -/
theorem μ_dvd_of_Nm_eq_zero {x : R8} (h : Nm x = 0) : μ ∣ x := by
  rw [μ_dvd_iff]
  have h0 : prodConj x = 0 := by rw [prodConj_eq_Nm, h, Int.cast_zero]
  have h1 := sumc_prodConj x
  rw [h0, sumc_zero, Int.modEq_iff_dvd, sub_zero] at h1
  have h2 : (17 : ℤ) ∣ sumc x ^ 8 := by
    generalize sumc x ^ 8 = t at h1
    omega
  exact prime_seventeen.dvd_of_dvd_pow h2

/-- A number of norm zero is divisible by every power of `μ`, with a quotient of norm zero. -/
theorem exists_μ_pow_mul (k : ℕ) : ∀ x : R8, Nm x = 0 → ∃ y : R8, x = μ ^ k * y ∧ Nm y = 0 := by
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

/-- Descent: a number of norm zero is 17 times a number of norm zero (it is divisible by `μ⁸`,
which is 17 times a unit), and the trace form of the quotient is smaller by the factor `17²`. -/
theorem eq_zero_of_Nm_eq_zero_aux (n : ℕ) : ∀ x : R8, T x ≤ n → Nm x = 0 → x = 0 := by
  induction n with
  | zero =>
    intro x hT _
    exact (T_eq_zero_iff x).mp (le_antisymm (by exact_mod_cast hT) (T_nonneg x))
  | succ n ih =>
    intro x hT hN
    obtain ⟨y, hx, hy⟩ := exists_μ_pow_mul 8 x hN
    have hx' : x = ((17 : ℤ) : R8) * (κ * y) := by
      rw [hx, μ_pow_eight, Int.cast_ofNat, mul_assoc]
    have hN' : Nm (κ * y) = 0 := by rw [Nm_mul, hy, mul_zero]
    have hT' : T x = 17 ^ 2 * T (κ * y) := by rw [hx', T_intCast_mul]
    have h0 := T_nonneg (κ * y)
    have hz : κ * y = 0 := by
      refine ih _ ?_ hN'
      push_cast at hT
      omega
    rw [hx', hz, mul_zero]

/-- **The norm vanishes only at zero.** -/
theorem Nm_eq_zero_iff (x : R8) : Nm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact eq_zero_of_Nm_eq_zero_aux (T x).toNat x (by have := T_nonneg x; omega) h
  · rintro rfl
    exact Nm_zero

theorem Nm_ne_zero {x : R8} (hx : x ≠ 0) : Nm x ≠ 0 := fun h => hx ((Nm_eq_zero_iff x).mp h)

/-! ### No zero divisors; units -/

instance : Nontrivial R8 := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors R8 where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have h1 : Nm x * Nm y = 0 := by rw [← Nm_mul, h, Nm_zero]
    rcases Int.mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl ((Nm_eq_zero_iff x).mp h2)
    · exact Or.inr ((Nm_eq_zero_iff y).mp h2)

instance : IsDomain R8 := NoZeroDivisors.to_isDomain R8

/-- **A number has an inverse exactly when its norm is `1` or `−1`.** -/
theorem isUnit_iff_Nm (x : R8) : IsUnit x ↔ Nm x = 1 ∨ Nm x = -1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : Nm (u : R8) * Nm ((u⁻¹ : R8ˣ) : R8) = 1 := by
      rw [← Nm_mul, Units.mul_inv, Nm_one]
    exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h1)
  · intro h
    have e := mul_adj x
    rcases h with h | h
    · refine IsUnit.of_mul_eq_one (adj x) ?_
      rw [e, h, Int.cast_one]
    · refine IsUnit.of_mul_eq_one (-adj x) ?_
      rw [mul_neg, e, h, Int.cast_neg, Int.cast_one, neg_neg]

/-! ### The eight conjugations -/

/-- The eight conjugations: the powers of the shift. -/
def conjs : Fin 8 → R8 →+* R8 :=
  ![RingHom.id R8, sh, sh.comp sh, sh.comp (sh.comp sh), sh.comp (sh.comp (sh.comp sh)),
    sh.comp (sh.comp (sh.comp (sh.comp sh))), sh.comp (sh.comp (sh.comp (sh.comp (sh.comp sh)))),
    sh.comp (sh.comp (sh.comp (sh.comp (sh.comp (sh.comp sh)))))]

@[simp] theorem conjs_zero (x : R8) : conjs 0 x = x := rfl
@[simp] theorem conjs_one (x : R8) : conjs 1 x = sh x := rfl
@[simp] theorem conjs_two (x : R8) : conjs 2 x = sh (sh x) := rfl
@[simp] theorem conjs_three (x : R8) : conjs 3 x = sh (sh (sh x)) := rfl
@[simp] theorem conjs_four (x : R8) : conjs 4 x = sh (sh (sh (sh x))) := rfl
@[simp] theorem conjs_five (x : R8) : conjs 5 x = sh (sh (sh (sh (sh x)))) := rfl
@[simp] theorem conjs_six (x : R8) : conjs 6 x = sh (sh (sh (sh (sh (sh x))))) := rfl
@[simp] theorem conjs_seven (x : R8) : conjs 7 x = sh (sh (sh (sh (sh (sh (sh x)))))) := rfl

/-- The eight conjugations, the norm and the trace form, in the form used by
`Fermat/Kummer/Conjugations.lean`. -/
def conj8 : Fermat.Kummer.Conjugations R8 8 where
  σ := conjs
  N := Nm
  norm_eq a := by
    rw [Fin.prod_univ_eight, conjs_zero, conjs_one, conjs_two, conjs_three, conjs_four, conjs_five,
      conjs_six, conjs_seven, ← prodConj_eq_Nm a, prodConj]
  tr_sq_nonneg x := ⟨T x, T_nonneg x, by
    rw [Fin.sum_univ_eight, conjs_zero, conjs_one, conjs_two, conjs_three, conjs_four, conjs_five,
      conjs_six, conjs_seven, tr_sq]⟩

@[simp] theorem conj8_N (x : R8) : conj8.N x = Nm x := rfl
@[simp] theorem conj8_σ (i : Fin 8) : conj8.σ i = conjs i := rfl

/-! ### The inequality of the means -/

/-- **The inequality of the means**: `8⁸·Nm² ≤ T⁸`. Read with real numbers: the product of the
squares of the eight conjugates is at most the eighth power of their mean. Here: the eight
conjugates of `x²` are squares, so `(their sum)⁸ − 8⁸·(their product)` is a sum of squares
(`Fermat.Kummer.isSumSq_amgm_eight`); it is a whole number, and a whole number that is a sum of
squares is not negative. -/
theorem amgm (x : R8) : 8 ^ 8 * Nm x ^ 2 ≤ T x ^ 8 := by
  have h0 : IsSumSq (x * x) := .mul_self x
  have h1 := Fermat.Kummer.isSumSq_map sh h0
  have h2 := Fermat.Kummer.isSumSq_map sh h1
  have h3 := Fermat.Kummer.isSumSq_map sh h2
  have h4 := Fermat.Kummer.isSumSq_map sh h3
  have h5 := Fermat.Kummer.isSumSq_map sh h4
  have h6 := Fermat.Kummer.isSumSq_map sh h5
  have h7 := Fermat.Kummer.isSumSq_map sh h6
  have h := Fermat.Kummer.isSumSq_amgm_eight h0 h1 h2 h3 h4 h5 h6 h7
  have hp : x * x * sh (x * x) * sh (sh (x * x)) * sh (sh (sh (x * x))) *
      sh (sh (sh (sh (x * x)))) * sh (sh (sh (sh (sh (x * x))))) *
      sh (sh (sh (sh (sh (sh (x * x)))))) * sh (sh (sh (sh (sh (sh (sh (x * x))))))) =
      ((Nm x ^ 2 : ℤ) : R8) := by
    have e := prodConj_eq_Nm (x * x)
    rw [Nm_mul] at e
    rw [pow_two]
    exact e
  have e : (((T x : ℤ) : R8)) ^ 8 - 8 ^ 8 * ((Nm x ^ 2 : ℤ) : R8) =
      ((T x ^ 8 - 8 ^ 8 * Nm x ^ 2 : ℤ) : R8) := by
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  rw [tr_sq, hp, e] at h
  have h8 := conj8.intCast_nonneg_of_isSumSq (by norm_num) h
  linarith

end Fermat.Seventeen.Eight

#print axioms Fermat.Seventeen.Eight.instCommRingR8
#print axioms Fermat.Seventeen.Eight.prodConj_eq_Nm
#print axioms Fermat.Seventeen.Eight.Nm_eq_nmf
#print axioms Fermat.Seventeen.Eight.Nm_eq_zero_iff
#print axioms Fermat.Seventeen.Eight.amgm
