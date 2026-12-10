import Fermat.Kummer.AmGmEight
import Fermat.Kummer.Conjugations
import Fermat.Seventeen.Eight.Core

/-! DOCSTRING -/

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
  mul_assoc x y z := by r8_ext <;> ring
  one_mul x := by r8_ext <;> ring
  mul_one x := by r8_ext <;> ring
  mul_comm x y := by r8_ext <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := rfl
  natCast_succ n := by r8_ext <;> push_cast <;> ring
  intCast_ofNat n := rfl
  intCast_negSucc n := rfl

@[simp] theorem ofNat_x0 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R8).x0 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x1 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R8).x1 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x2 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R8).x2 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x3 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R8).x3 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x4 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R8).x4 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x5 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R8).x5 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x6 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R8).x6 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x7 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R8).x7 = -OfNat.ofNat n := rfl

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
    (m : R8) ∣ x ↔ m ∣ x.x0 ∧ m ∣ x.x1 ∧ m ∣ x.x2 ∧ m ∣ x.x3 ∧ m ∣ x.x4 ∧ m ∣ x.x5 ∧ m ∣ x.x6 ∧ m ∣
      x.x7 := by
  constructor
  · rintro ⟨y, rfl⟩
    simp only [intCast_mul_x0, intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4,
      intCast_mul_x5, intCast_mul_x6, intCast_mul_x7]
    exact ⟨⟨y.x0, rfl⟩, ⟨y.x1, rfl⟩, ⟨y.x2, rfl⟩, ⟨y.x3, rfl⟩, ⟨y.x4, rfl⟩, ⟨y.x5, rfl⟩, ⟨y.x6,
      rfl⟩, ⟨y.x7, rfl⟩⟩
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
    x = (x.x0 : R8) * e0 + (x.x1 : R8) * e1 + (x.x2 : R8) * e2 + (x.x3 : R8) * e3 + (x.x4 : R8) *
      e4 + (x.x5 : R8) * e5 + (x.x6 : R8) * e6 + (x.x7 : R8) * e7 := by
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
    shf_x7, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5, mul_x6, mul_x7]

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
    T x = 17 *
      (x.x0 ^ 2 + x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 + x.x4 ^ 2 + x.x5 ^ 2 + x.x6 ^ 2 + x.x7 ^ 2) -
      2 * (x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7) ^ 2 := by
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

theorem Nm_zero : Nm 0 = 0 := by decide
theorem Nm_one : Nm 1 = 1 := by decide
theorem Nm_e0 : Nm e0 = 1 := by decide
theorem Nm_e1 : Nm e1 = 1 := by decide
theorem Nm_e2 : Nm e2 = 1 := by decide
theorem Nm_e3 : Nm e3 = 1 := by decide
theorem Nm_e4 : Nm e4 = 1 := by decide
theorem Nm_e5 : Nm e5 = 1 := by decide
theorem Nm_e6 : Nm e6 = 1 := by decide
theorem Nm_e7 : Nm e7 = 1 := by decide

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

/-- The product of the other seven conjugates: `x · adj x = Nm x`. -/
def adj (x : R8) : R8 :=
  sh x * sh (sh x) * sh (sh (sh x)) * sh (sh (sh (sh x))) * sh (sh (sh (sh (sh x)))) *
    sh (sh (sh (sh (sh (sh x))))) * sh (sh (sh (sh (sh (sh (sh x))))))

theorem mul_adj (x : R8) : x * adj x = ((Nm x : ℤ) : R8) := by
  rw [← prodConj_eq_Nm, prodConj, adj]; ring

theorem Nm_adj (x : R8) : Nm (adj x) = Nm x ^ 7 := by
  simp only [adj, Nm_mul, Nm_sh]; ring

/-- The product of the eight conjugates, taken in three steps along the chain of subfields:
`y = x · sh⁴x` (fixed by `sh⁴`), `z = y · sh²y` (fixed by `sh²`), and `z · sh z`. -/
theorem prodConj_eq_tower (x : R8) :
    prodConj x = x * (sh (sh (sh (sh x)))) *
        sh (sh (x * (sh (sh (sh (sh x)))))) *
      sh (x * (sh (sh (sh (sh x)))) *
        sh (sh (x * (sh (sh (sh (sh x))))))) := by
  simp only [prodConj, map_mul]; ring

/-- **The norm is the function `nmf` of `Core.lean`**, which computes it with three
multiplications (and three shifts) instead of seven. -/
theorem Nm_eq_nmf (x : R8) : Nm x = nmf x := by
  rw [Nm, prodConj_eq_tower]
  rfl

end Fermat.Seventeen.Eight
