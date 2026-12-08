import Fermat.Kummer.AmGm
import Fermat.Kummer.Conjugations
import Fermat.Thirteen.Six.Core

/-!
# Numbers with six whole-number components (the real numbers at 13)

A number of this file is six integers `(x0, x1, x2, x3, x4, x5)`, read as

    x0·t₁ + x1·t₂ + x2·t₄ + x3·t₅ + x4·t₃ + x5·t₆,

where `t_k = ζ^k + ζ^(−k)` for a 13th root of unity `ζ`. Neither `ζ` nor any real or complex
number appears below: a number *is* the sextuple, and the only thing taken from that reading is
the rule for multiplying two sextuples. Everything here is built from whole numbers only: `ℤ`,
`ℕ` and the structure `R6`. No real numbers, no number fields, no polynomials.

## The order of the six basis numbers

The basis is ordered so that each basis number is the previous one with its index doubled
modulo 13 (`1 → 2 → 4 → 8 → 16 = 3 → 6 → 12 = 1`, with `t₈ = t₅`, `t₁₆ = t₃`, `t₁₂ = t₁`):

    e0 = t₁,  e1 = t₂,  e2 = t₄,  e3 = t₅,  e4 = t₃,  e5 = t₆.

Then the conjugation `ζ ↦ ζ²` is the cyclic shift `sh (x0, …, x5) = (x5, x0, x1, x2, x3, x4)`.

## The rule of multiplication

It comes from `t_i·t_j = t_(i+j) + t_(i−j)`, with `t_k = t_(−k) = t_(13−k)`, `t₀ = 2` and
`t₁ + … + t₆ = −1`. So `2 = −2(t₁ + … + t₆)`: **the number one is the sextuple of six `−1`**, and
the whole number `n` is `(−n, …, −n)`. The six formulas of the product were computed by this
script (Python; only the grouping of the terms was tidied), and the whole table is checked
inside Lean by `tk_mul` below:

    order = [1, 2, 4, 5, 3, 6]                  # e0..e5 as indices of t
    pos = {t: k for k, t in enumerate(order)}
    def t(k):                                   # t_k as a sextuple
        k = min(k % 13, 13 - k % 13)
        if k == 0: return [-2] * 6              # t_0 = 2 = -2 (t_1 + ... + t_6)
        return [1 if pos[k] == c else 0 for c in range(6)]
    def prod(i, j):                             # e_i * e_j = t_(a+b) + t_(a-b)
        a, b = order[i], order[j]
        return [p + q for p, q in zip(t(a + b), t(a - b))]
    for c in range(6):                          # component c of x * y
        print(" + ".join(f"({prod(i, j)[c]}) * x.x{i} * y.x{j}"
                         for i in range(6) for j in range(6) if prod(i, j)[c] != 0))

Component 0 of `x·y` is `−2(x0y0 + x1y1 + x2y2 + x3y3 + x4y4) − x5y5` plus the five symmetric
pairs `(0,1), (1,4), (2,3), (2,4), (3,5)`; the other components are the same formula with all
indices shifted (the conjugation is a shift).

## What is in this file

* The type `R6` and its arithmetic, with a `CommRing` instance in which every axiom is an
  identity between integer polynomials (`ring` on each of the six components).
* The conjugation `sh`, a ring homomorphism with `sh⁶ = id` (`sh_six`).
* The form `T x = 13·(x0² + … + x5²) − 2·(x0 + … + x5)²`. It is never negative, vanishes only at
  zero, and is "the trace of the square": the six conjugates of `x²` add up to `T x` (`tr_sq`).
* The norm `Nm x`, **defined without writing down a form of degree six**: the product
  `prodConj x` of the six conjugates of `x` is fixed by the shift, so its six components are
  equal, and `Nm x` is minus the first of them: `prodConj x = Nm x` (`prodConj_eq_Nm`). The norm
  is multiplicative (`Nm_mul`), and `Nm (−x) = Nm x` (the degree is even). It can be negative:
  `Nm t₁ = −1` (`Nm_e0`).
* `Nm x = 0` only for `x = 0` (`Nm_eq_zero_iff`), by descent: an even norm forces six even
  components (`even_of_even_Nm`), and halving divides the norm by 64. The parity statement is
  proved by reducing the components modulo 2 (congruent numbers have congruent norms,
  `Nm_sub_dvd`) and computing the norm of the 64 sextuples of zeros and ones. Hence no zero
  divisors.
* Units are the numbers of norm `±1` (`isUnit_iff_Nm`); a whole number divides a sextuple
  exactly when it divides the six components (`intCast_dvd_iff`).
* The six conjugations as a `Fermat.Kummer.Conjugations R6 6` (`conj6`).
* **The inequality of the means** `6⁶·Nm² ≤ T⁶` (`amgm`): the six conjugates of `x²` are
  squares, so by `Fermat.Kummer.isSumSq_amgm_six` twice `(their sum)⁶ − 6⁶·(their product)` is
  a sum of squares; it is the whole number `2(T⁶ − 6⁶Nm²)`, and a whole number that is a sum of
  squares is `≥ 0` (`Fermat.Kummer.Conjugations.intCast_nonneg_of_isSumSq`).

All of this is classical: in the usual language these are the integers of the real subfield of
the field of 13th roots of unity (the cyclic sextic field of conductor 13), with its norm and its
trace form.

The type, its operations and the basis numbers `e0 … e5` are in
`Fermat/Thirteen/Six/Core.lean`, which imports nothing, so that the large certificate files
for division with remainder can be checked without loading Mathlib.

## A note for proofs that use this file

Do not ask Lean to see by computation (`rfl`, or `exact` up to unfolding) that two products of
several numbers are equal when they are not written the same way: it then unfolds the rule of
multiplication, and for a product of six factors (such as `prodConj`) it does not finish.
Rewrite to the same written form with `rw` or `simp only` (as in `conj6` below), or use `ring`.
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Thirteen.Six

@[simp] theorem zero_x0 : (0 : R6).x0 = 0 := rfl
@[simp] theorem zero_x1 : (0 : R6).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : R6).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : R6).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : R6).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : R6).x5 = 0 := rfl
@[simp] theorem one_x0 : (1 : R6).x0 = -1 := rfl
@[simp] theorem one_x1 : (1 : R6).x1 = -1 := rfl
@[simp] theorem one_x2 : (1 : R6).x2 = -1 := rfl
@[simp] theorem one_x3 : (1 : R6).x3 = -1 := rfl
@[simp] theorem one_x4 : (1 : R6).x4 = -1 := rfl
@[simp] theorem one_x5 : (1 : R6).x5 = -1 := rfl
@[simp] theorem add_x0 (x y : R6) : (x + y).x0 = x.x0 + y.x0 := rfl
@[simp] theorem add_x1 (x y : R6) : (x + y).x1 = x.x1 + y.x1 := rfl
@[simp] theorem add_x2 (x y : R6) : (x + y).x2 = x.x2 + y.x2 := rfl
@[simp] theorem add_x3 (x y : R6) : (x + y).x3 = x.x3 + y.x3 := rfl
@[simp] theorem add_x4 (x y : R6) : (x + y).x4 = x.x4 + y.x4 := rfl
@[simp] theorem add_x5 (x y : R6) : (x + y).x5 = x.x5 + y.x5 := rfl
@[simp] theorem neg_x0 (x : R6) : (-x).x0 = -x.x0 := rfl
@[simp] theorem neg_x1 (x : R6) : (-x).x1 = -x.x1 := rfl
@[simp] theorem neg_x2 (x : R6) : (-x).x2 = -x.x2 := rfl
@[simp] theorem neg_x3 (x : R6) : (-x).x3 = -x.x3 := rfl
@[simp] theorem neg_x4 (x : R6) : (-x).x4 = -x.x4 := rfl
@[simp] theorem neg_x5 (x : R6) : (-x).x5 = -x.x5 := rfl
@[simp] theorem sub_x0 (x y : R6) : (x - y).x0 = x.x0 - y.x0 := rfl
@[simp] theorem sub_x1 (x y : R6) : (x - y).x1 = x.x1 - y.x1 := rfl
@[simp] theorem sub_x2 (x y : R6) : (x - y).x2 = x.x2 - y.x2 := rfl
@[simp] theorem sub_x3 (x y : R6) : (x - y).x3 = x.x3 - y.x3 := rfl
@[simp] theorem sub_x4 (x y : R6) : (x - y).x4 = x.x4 - y.x4 := rfl
@[simp] theorem sub_x5 (x y : R6) : (x - y).x5 = x.x5 - y.x5 := rfl
@[simp] theorem mul_x0 (x y : R6) :
    (x * y).x0 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - x.x5 * y.x5 + (x.x0 * y.x1 + x.x1 * y.x0) + (x.x1 * y.x4 + x.x4 * y.x1) +
      (x.x2 * y.x3 + x.x3 * y.x2) + (x.x2 * y.x4 + x.x4 * y.x2) + (x.x3 * y.x5 + x.x5 * y.x3) := rfl
@[simp] theorem mul_x1 (x y : R6) :
    (x * y).x1 = -(x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) + (x.x0 * y.x4 + x.x4 * y.x0) +
      (x.x1 * y.x2 + x.x2 * y.x1) + (x.x2 * y.x5 + x.x5 * y.x2) + (x.x3 * y.x4 + x.x4 * y.x3) +
      (x.x3 * y.x5 + x.x5 * y.x3) := rfl
@[simp] theorem mul_x2 (x y : R6) :
    (x * y).x2 = -2 * (x.x0 * y.x0) - x.x1 * y.x1 - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) + (x.x0 * y.x3 + x.x3 * y.x0) +
      (x.x0 * y.x4 + x.x4 * y.x0) + (x.x1 * y.x5 + x.x5 * y.x1) + (x.x2 * y.x3 + x.x3 * y.x2) +
      (x.x4 * y.x5 + x.x5 * y.x4) := rfl
@[simp] theorem mul_x3 (x y : R6) :
    (x * y).x3 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - x.x2 * y.x2 - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) + (x.x0 * y.x2 + x.x2 * y.x0) +
      (x.x0 * y.x5 + x.x5 * y.x0) + (x.x1 * y.x4 + x.x4 * y.x1) + (x.x1 * y.x5 + x.x5 * y.x1) +
      (x.x3 * y.x4 + x.x4 * y.x3) := rfl
@[simp] theorem mul_x4 (x y : R6) :
    (x * y).x4 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - x.x3 * y.x3 -
      2 * (x.x4 * y.x4) - 2 * (x.x5 * y.x5) + (x.x0 * y.x1 + x.x1 * y.x0) +
      (x.x0 * y.x2 + x.x2 * y.x0) + (x.x1 * y.x3 + x.x3 * y.x1) + (x.x2 * y.x5 + x.x5 * y.x2) +
      (x.x4 * y.x5 + x.x5 * y.x4) := rfl
@[simp] theorem mul_x5 (x y : R6) :
    (x * y).x5 = -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      x.x4 * y.x4 - 2 * (x.x5 * y.x5) + (x.x0 * y.x3 + x.x3 * y.x0) + (x.x0 * y.x5 + x.x5 * y.x0) +
      (x.x1 * y.x2 + x.x2 * y.x1) + (x.x1 * y.x3 + x.x3 * y.x1) + (x.x2 * y.x4 + x.x4 * y.x2) := rfl
@[simp] theorem natCast_x0 (n : ℕ) : (n : R6).x0 = -(n : ℤ) := rfl
@[simp] theorem natCast_x1 (n : ℕ) : (n : R6).x1 = -(n : ℤ) := rfl
@[simp] theorem natCast_x2 (n : ℕ) : (n : R6).x2 = -(n : ℤ) := rfl
@[simp] theorem natCast_x3 (n : ℕ) : (n : R6).x3 = -(n : ℤ) := rfl
@[simp] theorem natCast_x4 (n : ℕ) : (n : R6).x4 = -(n : ℤ) := rfl
@[simp] theorem natCast_x5 (n : ℕ) : (n : R6).x5 = -(n : ℤ) := rfl
@[simp] theorem intCast_x0 (n : ℤ) : (n : R6).x0 = -n := rfl
@[simp] theorem intCast_x1 (n : ℤ) : (n : R6).x1 = -n := rfl
@[simp] theorem intCast_x2 (n : ℤ) : (n : R6).x2 = -n := rfl
@[simp] theorem intCast_x3 (n : ℤ) : (n : R6).x3 = -n := rfl
@[simp] theorem intCast_x4 (n : ℤ) : (n : R6).x4 = -n := rfl
@[simp] theorem intCast_x5 (n : ℤ) : (n : R6).x5 = -n := rfl

/-- Reduce an identity between numbers to six identities between integers. -/
macro "r6_ext" : tactic =>
  `(tactic| (ext <;>
    simp only [zero_x0, zero_x1, zero_x2, zero_x3, zero_x4, zero_x5, one_x0, one_x1, one_x2,
      one_x3, one_x4, one_x5, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, neg_x0, neg_x1,
      neg_x2, neg_x3, neg_x4, neg_x5, sub_x0, sub_x1, sub_x2, sub_x3, sub_x4, sub_x5, mul_x0,
      mul_x1, mul_x2, mul_x3, mul_x4, mul_x5, natCast_x0, natCast_x1, natCast_x2, natCast_x3,
      natCast_x4, natCast_x5, intCast_x0, intCast_x1, intCast_x2, intCast_x3, intCast_x4,
      intCast_x5]))
instance : CommRing R6 where
  add_assoc x y z := by r6_ext <;> ring
  zero_add x := by r6_ext <;> ring
  add_zero x := by r6_ext <;> ring
  add_comm x y := by r6_ext <;> ring
  neg_add_cancel x := by r6_ext <;> ring
  sub_eq_add_neg x y := by r6_ext <;> ring
  left_distrib x y z := by r6_ext <;> ring
  right_distrib x y z := by r6_ext <;> ring
  zero_mul x := by r6_ext <;> ring
  mul_zero x := by r6_ext <;> ring
  mul_assoc x y z := by r6_ext <;> ring
  one_mul x := by r6_ext <;> ring
  mul_one x := by r6_ext <;> ring
  mul_comm x y := by r6_ext <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := rfl
  natCast_succ n := by r6_ext <;> push_cast <;> ring
  intCast_ofNat n := rfl
  intCast_negSucc n := rfl

@[simp] theorem ofNat_x0 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R6).x0 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x1 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R6).x1 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x2 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R6).x2 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x3 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R6).x3 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x4 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R6).x4 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x5 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R6).x5 = -OfNat.ofNat n := rfl

/-- Reduce an identity between numbers to six identities between integers, unfolding numerals
and powers as well, and prove them by `ring`. -/
macro "r6" : tactic =>
  `(tactic| (ext <;>
    simp only [pow_succ, pow_zero, zero_x0, zero_x1, zero_x2, zero_x3, zero_x4, zero_x5, one_x0,
      one_x1, one_x2, one_x3, one_x4, one_x5, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5,
      neg_x0, neg_x1, neg_x2, neg_x3, neg_x4, neg_x5, sub_x0, sub_x1, sub_x2, sub_x3, sub_x4,
      sub_x5, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5, natCast_x0, natCast_x1, natCast_x2,
      natCast_x3, natCast_x4, natCast_x5, intCast_x0, intCast_x1, intCast_x2, intCast_x3,
      intCast_x4, intCast_x5, ofNat_x0, ofNat_x1, ofNat_x2, ofNat_x3, ofNat_x4, ofNat_x5] <;> ring))
/-- **Multiplying by a whole number multiplies the six components.** (The whole number `m` is
the sextuple `(−m, …, −m)`, so this is a statement about the rule of multiplication.) -/
theorem intCast_mul (m : ℤ) (x : R6) :
    (m : R6) * x = ⟨m * x.x0, m * x.x1, m * x.x2, m * x.x3, m * x.x4, m * x.x5⟩ := by r6

@[simp] theorem intCast_mul_x0 (m : ℤ) (x : R6) : ((m : R6) * x).x0 = m * x.x0 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x1 (m : ℤ) (x : R6) : ((m : R6) * x).x1 = m * x.x1 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x2 (m : ℤ) (x : R6) : ((m : R6) * x).x2 = m * x.x2 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x3 (m : ℤ) (x : R6) : ((m : R6) * x).x3 = m * x.x3 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x4 (m : ℤ) (x : R6) : ((m : R6) * x).x4 = m * x.x4 := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_x5 (m : ℤ) (x : R6) : ((m : R6) * x).x5 = m * x.x5 := by
  rw [intCast_mul]

/-- Different whole numbers are different sextuples. -/
instance : CharZero R6 where
  cast_injective m n h := by
    have := congrArg R6.x0 h
    simp only [natCast_x0] at this
    omega

theorem intCast_injective : Function.Injective (Int.cast : ℤ → R6) := by
  intro m n h
  have := congrArg R6.x0 h
  simp only [intCast_x0] at this
  omega

/-- A whole number divides a number exactly when it divides each component. -/
theorem intCast_dvd_iff (m : ℤ) (x : R6) :
    (m : R6) ∣ x ↔ m ∣ x.x0 ∧ m ∣ x.x1 ∧ m ∣ x.x2 ∧ m ∣ x.x3 ∧ m ∣ x.x4 ∧ m ∣ x.x5 := by
  constructor
  · rintro ⟨y, rfl⟩
    simp only [intCast_mul_x0, intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4,
      intCast_mul_x5]
    exact ⟨⟨y.x0, rfl⟩, ⟨y.x1, rfl⟩, ⟨y.x2, rfl⟩, ⟨y.x3, rfl⟩, ⟨y.x4, rfl⟩, ⟨y.x5, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩⟩
    refine ⟨⟨a, b, c, d, e, f⟩, ?_⟩
    rw [intCast_mul]
    ext
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact hf

theorem thirteen_dvd_iff (x : R6) :
    (13 : R6) ∣ x ↔ (13 : ℤ) ∣ x.x0 ∧ (13 : ℤ) ∣ x.x1 ∧ (13 : ℤ) ∣ x.x2 ∧ (13 : ℤ) ∣ x.x3 ∧
      (13 : ℤ) ∣ x.x4 ∧ (13 : ℤ) ∣ x.x5 := by
  have h := intCast_dvd_iff 13 x
  rwa [Int.cast_ofNat] at h

/-! ### The special numbers -/

/-- `t₁ = ζ + ζ⁻¹`, the basis number `e0`. -/
abbrev t1 : R6 := e0
/-- `t₂ = ζ² + ζ⁻²`, the basis number `e1`. -/
abbrev t2 : R6 := e1
/-- `t₃ = ζ³ + ζ⁻³`, the basis number `e4`. -/
abbrev t3 : R6 := e4
/-- `t₄ = ζ⁴ + ζ⁻⁴`, the basis number `e2`. -/
abbrev t4 : R6 := e2
/-- `t₅ = ζ⁵ + ζ⁻⁵`, the basis number `e3`. -/
abbrev t5 : R6 := e3
/-- `t₆ = ζ⁶ + ζ⁻⁶`, the basis number `e5`. -/
abbrev t6 : R6 := e5

/-- `t_k` for `k` modulo 13: `t₀ = 2` and `t_k = t_(13−k)`. -/
def tk : Fin 13 → R6 := ![2, t1, t2, t3, t4, t5, t6, t6, t5, t4, t3, t2, t1]

/-- **The whole table of multiplication, checked**: `t_i · t_j = t_(i+j) + t_(i−j)` for all
indices modulo 13. -/
theorem tk_mul : ∀ i j : Fin 13, tk i * tk j = tk (i + j) + tk (i - j) := by decide +kernel

theorem t1_sq : t1 * t1 = t2 + 2 := by decide
theorem t1_mul_t2 : t1 * t2 = t3 + t1 := by decide
theorem t5_mul_t6 : t5 * t6 = t2 + t1 := by decide
theorem t6_sq : t6 * t6 = t1 + 2 := by decide
theorem t_sum : t1 + t2 + t3 + t4 + t5 + t6 = -1 := by decide

/-- Every number is `x0·e0 + x1·e1 + x2·e2 + x3·e3 + x4·e4 + x5·e5`. -/
theorem eq_components (x : R6) :
    x = (x.x0 : R6) * e0 + (x.x1 : R6) * e1 + (x.x2 : R6) * e2 + (x.x3 : R6) * e3 +
      (x.x4 : R6) * e4 + (x.x5 : R6) * e5 := by
  simp only [e0, e1, e2, e3, e4, e5]; r6

/-! ### The conjugation -/

/-- The conjugation `ζ ↦ ζ²`: the cyclic shift `(x0, …, x5) ↦ (x5, x0, x1, x2, x3, x4)`. -/
def sh : R6 →+* R6 where
  toFun x := ⟨x.x5, x.x0, x.x1, x.x2, x.x3, x.x4⟩
  map_one' := by decide
  map_zero' := by decide
  map_add' x y := by r6
  map_mul' x y := by r6

@[simp] theorem sh_x0 (x : R6) : (sh x).x0 = x.x5 := rfl
@[simp] theorem sh_x1 (x : R6) : (sh x).x1 = x.x0 := rfl
@[simp] theorem sh_x2 (x : R6) : (sh x).x2 = x.x1 := rfl
@[simp] theorem sh_x3 (x : R6) : (sh x).x3 = x.x2 := rfl
@[simp] theorem sh_x4 (x : R6) : (sh x).x4 = x.x3 := rfl
@[simp] theorem sh_x5 (x : R6) : (sh x).x5 = x.x4 := rfl

theorem sh_e0 : sh e0 = e1 := by decide
theorem sh_e1 : sh e1 = e2 := by decide
theorem sh_e2 : sh e2 = e3 := by decide
theorem sh_e3 : sh e3 = e4 := by decide
theorem sh_e4 : sh e4 = e5 := by decide
theorem sh_e5 : sh e5 = e0 := by decide

/-- The conjugation doubles the index: it takes `t_k` to `t_(2k)`. -/
theorem sh_tk : ∀ k : Fin 13, sh (tk k) = tk (2 * k) := by decide +kernel

/-- Six shifts are the identity. -/
theorem sh_six (x : R6) : sh (sh (sh (sh (sh (sh x))))) = x := rfl

theorem sh_intCast (n : ℤ) : sh (n : R6) = n := map_intCast sh n

theorem sh_injective : Function.Injective sh := by
  intro x y h
  have := congrArg (fun z => sh (sh (sh (sh (sh z))))) h
  simpa only [sh_six] using this

/-- A number fixed by the shift is a whole number: its six components are equal. -/
theorem eq_intCast_of_sh_eq {z : R6} (h : sh z = z) : z = ((-z.x0 : ℤ) : R6) := by
  have h1 := congrArg R6.x1 h
  have h2 := congrArg R6.x2 h
  have h3 := congrArg R6.x3 h
  have h4 := congrArg R6.x4 h
  have h5 := congrArg R6.x5 h
  simp only [sh_x1, sh_x2, sh_x3, sh_x4, sh_x5] at h1 h2 h3 h4 h5
  ext <;> simp only [intCast_x0, intCast_x1, intCast_x2, intCast_x3, intCast_x4, intCast_x5] <;>
    omega

/-! ### The trace form -/

/-- The sum of the squares of the six conjugates, as a form in the components. -/
def T (x : R6) : ℤ :=
  13 * (x.x0 ^ 2 + x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 + x.x4 ^ 2 + x.x5 ^ 2) -
    2 * (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5) ^ 2

/-- The trace form as a sum of squares. -/
theorem T_eq (x : R6) :
    T x = x.x0 ^ 2 + x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 + x.x4 ^ 2 + x.x5 ^ 2 +
      2 * ((x.x0 - x.x1) ^ 2 + (x.x0 - x.x2) ^ 2 + (x.x0 - x.x3) ^ 2 + (x.x0 - x.x4) ^ 2 +
        (x.x0 - x.x5) ^ 2 + (x.x1 - x.x2) ^ 2 + (x.x1 - x.x3) ^ 2 + (x.x1 - x.x4) ^ 2 +
        (x.x1 - x.x5) ^ 2 + (x.x2 - x.x3) ^ 2 + (x.x2 - x.x4) ^ 2 + (x.x2 - x.x5) ^ 2 +
        (x.x3 - x.x4) ^ 2 + (x.x3 - x.x5) ^ 2 + (x.x4 - x.x5) ^ 2) := by
  simp only [T]; ring

theorem T_nonneg (x : R6) : 0 ≤ T x := by
  rw [T_eq]; positivity

theorem T_zero : T 0 = 0 := by decide
theorem T_one : T 1 = 6 := by decide

/-- The trace form vanishes only at zero. -/
theorem T_eq_zero_iff (x : R6) : T x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [T_eq] at h
    have hD : 0 ≤ (x.x0 - x.x1) ^ 2 + (x.x0 - x.x2) ^ 2 + (x.x0 - x.x3) ^ 2 +
        (x.x0 - x.x4) ^ 2 + (x.x0 - x.x5) ^ 2 + (x.x1 - x.x2) ^ 2 + (x.x1 - x.x3) ^ 2 +
        (x.x1 - x.x4) ^ 2 + (x.x1 - x.x5) ^ 2 + (x.x2 - x.x3) ^ 2 + (x.x2 - x.x4) ^ 2 +
        (x.x2 - x.x5) ^ 2 + (x.x3 - x.x4) ^ 2 + (x.x3 - x.x5) ^ 2 + (x.x4 - x.x5) ^ 2 := by
      positivity
    have h0 := sq_nonneg x.x0
    have h1 := sq_nonneg x.x1
    have h2 := sq_nonneg x.x2
    have h3 := sq_nonneg x.x3
    have h4 := sq_nonneg x.x4
    have h5 := sq_nonneg x.x5
    have e0 : x.x0 ^ 2 = 0 := by linarith
    have e1 : x.x1 ^ 2 = 0 := by linarith
    have e2 : x.x2 ^ 2 = 0 := by linarith
    have e3 : x.x3 ^ 2 = 0 := by linarith
    have e4 : x.x4 ^ 2 = 0 := by linarith
    have e5 : x.x5 ^ 2 = 0 := by linarith
    ext
    · exact pow_eq_zero_iff two_ne_zero |>.mp e0
    · exact pow_eq_zero_iff two_ne_zero |>.mp e1
    · exact pow_eq_zero_iff two_ne_zero |>.mp e2
    · exact pow_eq_zero_iff two_ne_zero |>.mp e3
    · exact pow_eq_zero_iff two_ne_zero |>.mp e4
    · exact pow_eq_zero_iff two_ne_zero |>.mp e5
  · rintro rfl
    exact T_zero

theorem T_pos {x : R6} (hx : x ≠ 0) : 0 < T x :=
  lt_of_le_of_ne (T_nonneg x) (fun h => hx ((T_eq_zero_iff x).mp h.symm))

theorem T_sh (x : R6) : T (sh x) = T x := by
  simp only [T, sh_x0, sh_x1, sh_x2, sh_x3, sh_x4, sh_x5]; ring

theorem T_neg (x : R6) : T (-x) = T x := by
  simp only [T, neg_x0, neg_x1, neg_x2, neg_x3, neg_x4, neg_x5]; ring

theorem T_intCast (n : ℤ) : T (n : R6) = 6 * n ^ 2 := by
  simp only [T, intCast_x0, intCast_x1, intCast_x2, intCast_x3, intCast_x4, intCast_x5]; ring

theorem T_intCast_mul (m : ℤ) (x : R6) : T ((m : R6) * x) = m ^ 2 * T x := by
  simp only [T, intCast_mul_x0, intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4,
    intCast_mul_x5]
  ring

/-- **The form `T` is the trace of the square**: the six conjugates of `x²` add up to `T x`. -/
theorem tr_sq (x : R6) :
    x * x + sh (x * x) + sh (sh (x * x)) + sh (sh (sh (x * x))) + sh (sh (sh (sh (x * x)))) +
      sh (sh (sh (sh (sh (x * x))))) = ((T x : ℤ) : R6) := by
  ext <;> simp only [T, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, sh_x0, sh_x1, sh_x2,
    sh_x3, sh_x4, sh_x5, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5, intCast_x0, intCast_x1,
    intCast_x2, intCast_x3, intCast_x4, intCast_x5] <;> ring

/-! ### The norm -/

/-- The product of the six conjugates of a number. -/
def prodConj (x : R6) : R6 :=
  x * sh x * sh (sh x) * sh (sh (sh x)) * sh (sh (sh (sh x))) * sh (sh (sh (sh (sh x))))

theorem prodConj_mul (x y : R6) : prodConj (x * y) = prodConj x * prodConj y := by
  simp only [prodConj, map_mul]; ring

theorem prodConj_sh (x : R6) : prodConj (sh x) = prodConj x := by
  simp only [prodConj, sh_six]; ring

theorem prodConj_neg (x : R6) : prodConj (-x) = prodConj x := by
  simp only [prodConj, map_neg]; ring

/-- The product of the six conjugates is fixed by the conjugation. -/
theorem sh_prodConj (x : R6) : sh (prodConj x) = prodConj x := by
  simp only [prodConj, map_mul, sh_six]; ring

/-- The norm: the product of the six conjugates, which is a whole number. No form of degree six
is written down: the product is fixed by the shift, so its six components are equal, and the
norm is minus the first of them (the whole number `n` is the sextuple of six `−n`). -/
def Nm (x : R6) : ℤ := -(prodConj x).x0

/-- **The norm is the product of the six conjugates.** -/
theorem prodConj_eq_Nm (x : R6) : prodConj x = ((Nm x : ℤ) : R6) :=
  eq_intCast_of_sh_eq (sh_prodConj x)

/-- **The norm is multiplicative.** -/
theorem Nm_mul (x y : R6) : Nm (x * y) = Nm x * Nm y := by
  apply intCast_injective
  rw [Int.cast_mul, ← prodConj_eq_Nm, ← prodConj_eq_Nm, ← prodConj_eq_Nm, prodConj_mul]

theorem Nm_zero : Nm 0 = 0 := by decide
theorem Nm_one : Nm 1 = 1 := by decide
theorem Nm_e0 : Nm e0 = -1 := by decide
theorem Nm_e1 : Nm e1 = -1 := by decide
theorem Nm_e2 : Nm e2 = -1 := by decide
theorem Nm_e3 : Nm e3 = -1 := by decide
theorem Nm_e4 : Nm e4 = -1 := by decide
theorem Nm_e5 : Nm e5 = -1 := by decide

theorem Nm_sh (x : R6) : Nm (sh x) = Nm x := by
  simp only [Nm, prodConj_sh]

/-- The norm has even degree: it does not change with the sign of its argument. -/
theorem Nm_neg (x : R6) : Nm (-x) = Nm x := by
  simp only [Nm, prodConj_neg]

theorem Nm_intCast (n : ℤ) : Nm (n : R6) = n ^ 6 := by
  apply intCast_injective
  rw [← prodConj_eq_Nm, Int.cast_pow]
  simp only [prodConj, sh_intCast]
  ring

theorem Nm_intCast_mul (m : ℤ) (x : R6) : Nm ((m : R6) * x) = m ^ 6 * Nm x := by
  rw [Nm_mul, Nm_intCast]

theorem Nm_pow (x : R6) (n : ℕ) : Nm (x ^ n) = Nm x ^ n := by
  induction n with
  | zero => simp [Nm_one]
  | succ n ih => rw [pow_succ, pow_succ, Nm_mul, ih]

theorem Nm_dvd {x y : R6} (h : x ∣ y) : Nm x ∣ Nm y := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨Nm z, Nm_mul x z⟩

/-- The product of the other five conjugates: `x · adj x = Nm x`. -/
def adj (x : R6) : R6 :=
  sh x * sh (sh x) * sh (sh (sh x)) * sh (sh (sh (sh x))) * sh (sh (sh (sh (sh x))))

theorem mul_adj (x : R6) : x * adj x = ((Nm x : ℤ) : R6) := by
  rw [← prodConj_eq_Nm, prodConj, adj]; ring

theorem Nm_adj (x : R6) : Nm (adj x) = Nm x ^ 5 := by
  simp only [adj, Nm_mul, Nm_sh]; ring

/-! ### The norm vanishes only at zero -/

/-- Congruent numbers have congruent products of conjugates. -/
theorem prodConj_sub_dvd (m : ℤ) {x y : R6} (h : (m : R6) ∣ x - y) :
    (m : R6) ∣ prodConj x - prodConj y := by
  have hs : ∀ {u v : R6}, (m : R6) ∣ u - v → (m : R6) ∣ sh u - sh v := by
    intro u v huv
    have := map_dvd sh huv
    rwa [sh_intCast, map_sub] at this
  have h1 := hs h
  have h2 := hs h1
  have h3 := hs h2
  have h4 := hs h3
  have h5 := hs h4
  exact dvd_mul_sub_mul (dvd_mul_sub_mul (dvd_mul_sub_mul (dvd_mul_sub_mul
    (dvd_mul_sub_mul h h1) h2) h3) h4) h5

/-- **Congruent numbers have congruent norms.** -/
theorem Nm_sub_dvd (m : ℤ) {x y : R6} (h : (m : R6) ∣ x - y) : m ∣ Nm x - Nm y := by
  have h1 := prodConj_sub_dvd m h
  rw [prodConj_eq_Nm, prodConj_eq_Nm, ← Int.cast_sub, intCast_dvd_iff] at h1
  have h2 := h1.1
  rw [intCast_x0] at h2
  exact (dvd_neg).mp h2

/-- The norms of the 63 nonzero sextuples of zeros and ones are odd (a computation). -/
theorem bits_eq_zero_of_even_Nm : ∀ a ∈ ([0, 1] : List ℤ), ∀ b ∈ ([0, 1] : List ℤ),
    ∀ c ∈ ([0, 1] : List ℤ), ∀ d ∈ ([0, 1] : List ℤ), ∀ e ∈ ([0, 1] : List ℤ),
    ∀ f ∈ ([0, 1] : List ℤ), Nm ⟨a, b, c, d, e, f⟩ % 2 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  decide +kernel

/-- **An even norm forces six even components** (2 stays prime in these numbers): reduce the
components modulo 2, which does not change the parity of the norm, and look at the 64 cases. -/
theorem even_of_even_Nm {x : R6} (h : Even (Nm x)) :
    Even x.x0 ∧ Even x.x1 ∧ Even x.x2 ∧ Even x.x3 ∧ Even x.x4 ∧ Even x.x5 := by
  have hd : ((2 : ℤ) : R6) ∣
      x - ⟨x.x0 % 2, x.x1 % 2, x.x2 % 2, x.x3 % 2, x.x4 % 2, x.x5 % 2⟩ := by
    rw [intCast_dvd_iff]
    simp only [sub_x0, sub_x1, sub_x2, sub_x3, sub_x4, sub_x5]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have h1 := Nm_sub_dvd 2 hd
  have h2 : (2 : ℤ) ∣ Nm x := even_iff_two_dvd.mp h
  have hm : ∀ n : ℤ, n % 2 ∈ ([0, 1] : List ℤ) := fun n => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Int.emod_two_eq_zero_or_one n
  have h3 := bits_eq_zero_of_even_Nm _ (hm x.x0) _ (hm x.x1) _ (hm x.x2) _ (hm x.x3) _ (hm x.x4)
    _ (hm x.x5) (by omega)
  simp only [Int.even_iff]
  exact h3

/-- Descent: a sextuple of norm zero has six even components, and its half has norm zero. -/
theorem eq_zero_of_Nm_eq_zero_aux (n : ℕ) : ∀ x : R6, T x ≤ n → Nm x = 0 → x = 0 := by
  induction n with
  | zero =>
    intro x hT _
    exact (T_eq_zero_iff x).mp (le_antisymm (by exact_mod_cast hT) (T_nonneg x))
  | succ n ih =>
    intro x hT hN
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩⟩ :=
      even_of_even_Nm (x := x) (by rw [hN]; exact Even.zero)
    have hx : x = (2 : ℤ) * (⟨a, b, c, d, e, f⟩ : R6) := by
      rw [intCast_mul]; ext <;> simp only <;> omega
    have hN' : Nm (⟨a, b, c, d, e, f⟩ : R6) = 0 := by
      have h64 : Nm x = 2 ^ 6 * Nm (⟨a, b, c, d, e, f⟩ : R6) := by rw [hx, Nm_intCast_mul]
      omega
    have hT' : T x = 2 ^ 2 * T (⟨a, b, c, d, e, f⟩ : R6) := by rw [hx, T_intCast_mul]
    have h0 := T_nonneg (⟨a, b, c, d, e, f⟩ : R6)
    have hy : (⟨a, b, c, d, e, f⟩ : R6) = 0 := by
      refine ih _ ?_ hN'
      push_cast at hT
      by_cases hz : T (⟨a, b, c, d, e, f⟩ : R6) = 0
      · rw [hz]; positivity
      · omega
    rw [hx, hy, mul_zero]

/-- **The norm vanishes only at zero.** -/
theorem Nm_eq_zero_iff (x : R6) : Nm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact eq_zero_of_Nm_eq_zero_aux (T x).toNat x (by have := T_nonneg x; omega) h
  · rintro rfl
    exact Nm_zero

theorem Nm_ne_zero {x : R6} (hx : x ≠ 0) : Nm x ≠ 0 := fun h => hx ((Nm_eq_zero_iff x).mp h)

/-! ### No zero divisors; units -/

instance : Nontrivial R6 := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors R6 where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have h1 : Nm x * Nm y = 0 := by rw [← Nm_mul, h, Nm_zero]
    rcases Int.mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl ((Nm_eq_zero_iff x).mp h2)
    · exact Or.inr ((Nm_eq_zero_iff y).mp h2)

instance : IsDomain R6 := NoZeroDivisors.to_isDomain R6

/-- **A number has an inverse exactly when its norm is `1` or `−1`.** -/
theorem isUnit_iff_Nm (x : R6) : IsUnit x ↔ Nm x = 1 ∨ Nm x = -1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : Nm (u : R6) * Nm ((u⁻¹ : R6ˣ) : R6) = 1 := by
      rw [← Nm_mul, Units.mul_inv, Nm_one]
    exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h1)
  · intro h
    have e := mul_adj x
    rcases h with h | h
    · refine IsUnit.of_mul_eq_one (adj x) ?_
      rw [e, h, Int.cast_one]
    · refine IsUnit.of_mul_eq_one (-adj x) ?_
      rw [mul_neg, e, h, Int.cast_neg, Int.cast_one, neg_neg]

/-! ### The six conjugations -/

/-- The six conjugations: the powers of the shift. -/
def conjs : Fin 6 → R6 →+* R6 :=
  ![RingHom.id R6, sh, sh.comp sh, sh.comp (sh.comp sh), sh.comp (sh.comp (sh.comp sh)),
    sh.comp (sh.comp (sh.comp (sh.comp sh)))]

@[simp] theorem conjs_zero (x : R6) : conjs 0 x = x := rfl
@[simp] theorem conjs_one (x : R6) : conjs 1 x = sh x := rfl
@[simp] theorem conjs_two (x : R6) : conjs 2 x = sh (sh x) := rfl
@[simp] theorem conjs_three (x : R6) : conjs 3 x = sh (sh (sh x)) := rfl
@[simp] theorem conjs_four (x : R6) : conjs 4 x = sh (sh (sh (sh x))) := rfl
@[simp] theorem conjs_five (x : R6) : conjs 5 x = sh (sh (sh (sh (sh x)))) := rfl

/-- The six conjugations, the norm and the trace form, in the form used by
`Fermat/Kummer/Conjugations.lean`. -/
def conj6 : Fermat.Kummer.Conjugations R6 6 where
  σ := conjs
  N := Nm
  norm_eq a := by
    rw [Fin.prod_univ_six, conjs_zero, conjs_one, conjs_two, conjs_three, conjs_four,
      conjs_five, ← prodConj_eq_Nm a, prodConj]
  tr_sq_nonneg x := ⟨T x, T_nonneg x, by
    rw [Fin.sum_univ_six, conjs_zero, conjs_one, conjs_two, conjs_three, conjs_four,
      conjs_five, tr_sq]⟩

@[simp] theorem conj6_N (x : R6) : conj6.N x = Nm x := rfl
@[simp] theorem conj6_σ (i : Fin 6) : conj6.σ i = conjs i := rfl

/-! ### The inequality of the means -/

/-- **The inequality of the means**: `6⁶·Nm² ≤ T⁶`. Read with real numbers: the product of the
squares of the six conjugates is at most the sixth power of their mean. Here: the six conjugates
of `x²` are squares, so twice `(their sum)⁶ − 6⁶·(their product)` is a sum of squares
(`Fermat.Kummer.isSumSq_amgm_six`); it is a whole number, and a whole number that is a sum of
squares is not negative. -/
theorem amgm (x : R6) : 6 ^ 6 * Nm x ^ 2 ≤ T x ^ 6 := by
  have h0 : IsSumSq (x * x) := .mul_self x
  have h1 := Fermat.Kummer.isSumSq_map sh h0
  have h2 := Fermat.Kummer.isSumSq_map sh h1
  have h3 := Fermat.Kummer.isSumSq_map sh h2
  have h4 := Fermat.Kummer.isSumSq_map sh h3
  have h5 := Fermat.Kummer.isSumSq_map sh h4
  have h := Fermat.Kummer.isSumSq_amgm_six h0 h1 h2 h3 h4 h5
  have hp : x * x * sh (x * x) * sh (sh (x * x)) * sh (sh (sh (x * x))) *
      sh (sh (sh (sh (x * x)))) * sh (sh (sh (sh (sh (x * x))))) = ((Nm x ^ 2 : ℤ) : R6) := by
    have e := prodConj_eq_Nm (x * x)
    rw [Nm_mul] at e
    rw [pow_two]
    exact e
  have e : 2 * ((((T x : ℤ) : R6)) ^ 6 - 6 ^ 6 * ((Nm x ^ 2 : ℤ) : R6)) =
      ((2 * (T x ^ 6 - 6 ^ 6 * Nm x ^ 2) : ℤ) : R6) := by
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  rw [tr_sq, hp, e] at h
  have h6 := conj6.intCast_nonneg_of_isSumSq (by norm_num) h
  linarith

/-- A number with `T < 6m²` has `Nm² < m¹²`. -/
theorem Nm_sq_lt {y : R6} {m : ℤ} (h : T y < 6 * m ^ 2) : Nm y ^ 2 < m ^ 12 := by
  have h1 : T y ^ 6 < (6 * m ^ 2) ^ 6 := pow_lt_pow_left₀ h (T_nonneg y) (by norm_num)
  have h2 := amgm y
  have h3 : (6 * m ^ 2) ^ 6 = 6 ^ 6 * m ^ 12 := by ring
  rw [h3] at h1
  have h4 : (6 : ℤ) ^ 6 * Nm y ^ 2 < 6 ^ 6 * m ^ 12 := lt_of_le_of_lt h2 h1
  exact lt_of_mul_lt_mul_left h4 (by norm_num)

/-- A number with `T < 6m²` has `|Nm| < m⁶`. -/
theorem abs_Nm_lt {y : R6} {m : ℤ} (hm : 0 < m) (h : T y < 6 * m ^ 2) : |Nm y| < m ^ 6 := by
  have h1 : Nm y ^ 2 < (m ^ 6) ^ 2 := by
    have := Nm_sq_lt h
    calc Nm y ^ 2 < m ^ 12 := this
      _ = (m ^ 6) ^ 2 := by ring
  have h2 := sq_lt_sq.mp h1
  rwa [abs_of_pos (by positivity : (0 : ℤ) < m ^ 6)] at h2

end Fermat.Thirteen.Six

#print axioms Fermat.Thirteen.Six.instCommRingR6
#print axioms Fermat.Thirteen.Six.prodConj_eq_Nm
#print axioms Fermat.Thirteen.Six.Nm_eq_zero_iff
#print axioms Fermat.Thirteen.Six.amgm
