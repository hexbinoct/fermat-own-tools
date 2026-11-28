import Fermat.Five.PlainForm
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Units

/-!
# Numbers with four whole-number components

A number of this file is four integers `(a, b, c, d)`, read as `a + bζ + cζ² + dζ³` with the rule
`ζ⁴ = −1 − ζ − ζ² − ζ³` (so `ζ⁵ = 1`). Nothing else is assumed about `ζ`: there is no complex
number here, only the four integers and an explicit rule for multiplying two quadruples.

This is the number system that the open half of `x⁵ + y⁵ = 2z⁵` needs (queue item Q16), and the
smallest case of the machinery for exponent 11 (Q3, ten components).

## What is in this file

* The type `Z5` and its arithmetic. It is given a `CommRing` instance, with every axiom proved
  here by an identity between integer polynomials (`ring` on each of the four components). So
  `ring`, `∣`, `IsCoprime`, powers and so on are available for these numbers, and what the kernel
  checks stays inside the integers: the instance is defined in this file, it is not one of
  Mathlib's rings of algebraic numbers. (The alternative, bare functions on quadruples as in
  `Fermat/Five/PlainForm.lean`, would make every later statement about a product of three or four
  numbers a hand-written identity in sixteen variables; with four components instead of two that
  is no longer practical.)
* The four conjugates `ζ ↦ ζ^k`: the identity, `σ₂`, `σ₃` and `conj = σ₄`, as explicit linear
  maps on the components, each compatible with sum and product.
* The norm `Nm α`, an explicit integer quartic form in `(a, b, c, d)`:
  `Nm = P² + PQ − Q²`, where `α · conj α = P + Qη` (`η = −ζ² − ζ³`, the golden number) and
  `P`, `Q` are integer quadratic forms. Proved: `α · σ₂α · σ₃α · conj α` is the integer `Nm α`
  (`Nm_eq`); `Nm (αβ) = Nm α · Nm β` (`Nm_mul`); `Nm α ≥ 0` (`Nm_nonneg`, from the identity
  `16·Nm = q₁² + 5q₂² + 5q₃² + 5q₄²`); `Nm α = 0` only for `α = 0` (`Nm_eq_zero`).
* Consequences: no zero divisors; `α` has an inverse exactly when `Nm α = 1` (`isUnit_iff`).
* `4·Nm α ≤ (Tr α)²` with `Tr α = 2P + Q = (5·Σaᵢ² − (Σaᵢ)²)/2` (`four_Nm_le`), the inequality
  behind division with remainder in `Fermat/Zeta5/Euclid.lean`.

All of this is classical (Kummer, 1840s; the norm form and its positivity are older). The
formulas were found with PARI/GP (`experiments/path_n_zeta5_norm.gp`) and are proved here.
-/

namespace Fermat.Zeta5

/-- A number `a + bζ + cζ² + dζ³`: four integers. -/
@[ext]
structure Z5 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace Z5

instance : Zero Z5 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Z5 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Z5 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg Z5 := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Sub Z5 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩

/-- The product, from `ζ⁴ = −1 − ζ − ζ² − ζ³`, `ζ⁵ = 1`, `ζ⁶ = ζ`. -/
instance : Mul Z5 := ⟨fun x y =>
  ⟨x.a * y.a - x.b * y.d + x.c * (y.d - y.c) + x.d * (y.c - y.b),
   x.a * y.b + x.b * (y.a - y.d) - x.c * y.c + x.d * (y.d - y.b),
   x.a * y.c + x.b * (y.b - y.d) + x.c * (y.a - y.c) - x.d * y.b,
   x.a * y.d + x.b * (y.c - y.d) + x.c * (y.b - y.c) + x.d * (y.a - y.b)⟩⟩

instance : NatCast Z5 := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
instance : IntCast Z5 := ⟨fun n => ⟨n, 0, 0, 0⟩⟩

theorem zero_a : (0 : Z5).a = 0 := rfl
theorem zero_b : (0 : Z5).b = 0 := rfl
theorem zero_c : (0 : Z5).c = 0 := rfl
theorem zero_d : (0 : Z5).d = 0 := rfl
theorem one_a : (1 : Z5).a = 1 := rfl
theorem one_b : (1 : Z5).b = 0 := rfl
theorem one_c : (1 : Z5).c = 0 := rfl
theorem one_d : (1 : Z5).d = 0 := rfl
theorem add_a (x y : Z5) : (x + y).a = x.a + y.a := rfl
theorem add_b (x y : Z5) : (x + y).b = x.b + y.b := rfl
theorem add_c (x y : Z5) : (x + y).c = x.c + y.c := rfl
theorem add_d (x y : Z5) : (x + y).d = x.d + y.d := rfl
theorem neg_a (x : Z5) : (-x).a = -x.a := rfl
theorem neg_b (x : Z5) : (-x).b = -x.b := rfl
theorem neg_c (x : Z5) : (-x).c = -x.c := rfl
theorem neg_d (x : Z5) : (-x).d = -x.d := rfl
theorem sub_a (x y : Z5) : (x - y).a = x.a - y.a := rfl
theorem sub_b (x y : Z5) : (x - y).b = x.b - y.b := rfl
theorem sub_c (x y : Z5) : (x - y).c = x.c - y.c := rfl
theorem sub_d (x y : Z5) : (x - y).d = x.d - y.d := rfl
theorem mul_a (x y : Z5) :
    (x * y).a = x.a * y.a - x.b * y.d + x.c * (y.d - y.c) + x.d * (y.c - y.b) := rfl
theorem mul_b (x y : Z5) :
    (x * y).b = x.a * y.b + x.b * (y.a - y.d) - x.c * y.c + x.d * (y.d - y.b) := rfl
theorem mul_c (x y : Z5) :
    (x * y).c = x.a * y.c + x.b * (y.b - y.d) + x.c * (y.a - y.c) - x.d * y.b := rfl
theorem mul_d (x y : Z5) :
    (x * y).d = x.a * y.d + x.b * (y.c - y.d) + x.c * (y.b - y.c) + x.d * (y.a - y.b) := rfl
theorem natCast_a (n : ℕ) : (n : Z5).a = n := rfl
theorem natCast_b (n : ℕ) : (n : Z5).b = 0 := rfl
theorem natCast_c (n : ℕ) : (n : Z5).c = 0 := rfl
theorem natCast_d (n : ℕ) : (n : Z5).d = 0 := rfl
theorem intCast_a (n : ℤ) : (n : Z5).a = n := rfl
theorem intCast_b (n : ℤ) : (n : Z5).b = 0 := rfl
theorem intCast_c (n : ℤ) : (n : Z5).c = 0 := rfl
theorem intCast_d (n : ℤ) : (n : Z5).d = 0 := rfl

/-- Reduce an identity between numbers to four identities between integers. -/
macro "z5_ext" : tactic =>
  `(tactic| (ext <;>
    simp only [zero_a, zero_b, zero_c, zero_d, one_a, one_b, one_c, one_d, add_a, add_b, add_c,
      add_d, neg_a, neg_b, neg_c, neg_d, sub_a, sub_b, sub_c, sub_d, mul_a, mul_b, mul_c, mul_d,
      natCast_a, natCast_b, natCast_c, natCast_d, intCast_a, intCast_b, intCast_c, intCast_d]))

instance : CommRing Z5 where
  add_assoc x y z := by z5_ext <;> ring
  zero_add x := by z5_ext <;> ring
  add_zero x := by z5_ext <;> ring
  add_comm x y := by z5_ext <;> ring
  neg_add_cancel x := by z5_ext <;> ring
  sub_eq_add_neg x y := by z5_ext <;> ring
  left_distrib x y z := by z5_ext <;> ring
  right_distrib x y z := by z5_ext <;> ring
  zero_mul x := by z5_ext <;> ring
  mul_zero x := by z5_ext <;> ring
  mul_assoc x y z := by z5_ext <;> ring
  one_mul x := by z5_ext <;> ring
  mul_one x := by z5_ext <;> ring
  mul_comm x y := by z5_ext <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := rfl
  natCast_succ n := by z5_ext <;> simp
  intCast_ofNat n := rfl
  intCast_negSucc n := rfl

theorem ofNat_a (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Z5).a = OfNat.ofNat n := rfl
theorem ofNat_b (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Z5).b = 0 := rfl
theorem ofNat_c (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Z5).c = 0 := rfl
theorem ofNat_d (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Z5).d = 0 := rfl

/-- Reduce an identity between numbers to four identities between integers, unfolding numerals
and powers as well. -/
macro "z5" : tactic =>
  `(tactic| (ext <;>
    simp only [pow_succ, pow_zero, zero_a, zero_b, zero_c, zero_d, one_a, one_b, one_c, one_d,
      add_a, add_b, add_c, add_d, neg_a, neg_b, neg_c, neg_d, sub_a, sub_b, sub_c, sub_d, mul_a,
      mul_b, mul_c, mul_d, natCast_a, natCast_b, natCast_c, natCast_d, intCast_a, intCast_b,
      intCast_c, intCast_d, ofNat_a, ofNat_b, ofNat_c, ofNat_d] <;> ring))

/-! ### The special numbers -/

/-- The fifth root of unity. -/
def ζ : Z5 := ⟨0, 1, 0, 0⟩

/-- `λ = 1 − ζ`, the number of norm 5. -/
def lam : Z5 := ⟨1, -1, 0, 0⟩

/-- The golden number `η = −ζ² − ζ³`, `η² = η + 1`. -/
def η : Z5 := ⟨0, 0, -1, -1⟩

theorem ζ_pow_five : ζ ^ 5 = 1 := by decide
theorem ζ_pow_four : ζ ^ 4 = -1 - ζ - ζ ^ 2 - ζ ^ 3 := by decide
theorem lam_eq : lam = 1 - ζ := by decide
theorem η_eq : η = -ζ ^ 2 - ζ ^ 3 := by decide
theorem η_sq : η ^ 2 = η + 1 := by decide

/-- Every number is `a + bζ + cζ² + dζ³`. -/
theorem eq_components (x : Z5) :
    x = (x.a : Z5) + (x.b : Z5) * ζ + (x.c : Z5) * ζ ^ 2 + (x.d : Z5) * ζ ^ 3 := by
  simp only [ζ]; z5

/-! ### The conjugates `ζ ↦ ζ^k` -/

/-- `σ₂ : ζ ↦ ζ²`. -/
def sig2 : Z5 →+* Z5 where
  toFun x := ⟨x.a - x.c, x.d - x.c, x.b - x.c, -x.c⟩
  map_one' := by decide
  map_zero' := by decide
  map_add' x y := by z5
  map_mul' x y := by z5

/-- `σ₃ : ζ ↦ ζ³`. -/
def sig3 : Z5 →+* Z5 where
  toFun x := ⟨x.a - x.d, x.c - x.d, -x.d, x.b - x.d⟩
  map_one' := by decide
  map_zero' := by decide
  map_add' x y := by z5
  map_mul' x y := by z5

/-- `conj = σ₄ : ζ ↦ ζ⁴ = ζ⁻¹`. Read with complex numbers, this is complex conjugation. -/
def conj : Z5 →+* Z5 where
  toFun x := ⟨x.a - x.b, -x.b, x.d - x.b, x.c - x.b⟩
  map_one' := by decide
  map_zero' := by decide
  map_add' x y := by z5
  map_mul' x y := by z5

theorem sig2_a (x : Z5) : (sig2 x).a = x.a - x.c := rfl
theorem sig2_b (x : Z5) : (sig2 x).b = x.d - x.c := rfl
theorem sig2_c (x : Z5) : (sig2 x).c = x.b - x.c := rfl
theorem sig2_d (x : Z5) : (sig2 x).d = -x.c := rfl
theorem sig3_a (x : Z5) : (sig3 x).a = x.a - x.d := rfl
theorem sig3_b (x : Z5) : (sig3 x).b = x.c - x.d := rfl
theorem sig3_c (x : Z5) : (sig3 x).c = -x.d := rfl
theorem sig3_d (x : Z5) : (sig3 x).d = x.b - x.d := rfl
theorem conj_a (x : Z5) : (conj x).a = x.a - x.b := rfl
theorem conj_b (x : Z5) : (conj x).b = -x.b := rfl
theorem conj_c (x : Z5) : (conj x).c = x.d - x.b := rfl
theorem conj_d (x : Z5) : (conj x).d = x.c - x.b := rfl

theorem sig2_ζ : sig2 ζ = ζ ^ 2 := by decide
theorem sig3_ζ : sig3 ζ = ζ ^ 3 := by decide
theorem conj_ζ : conj ζ = ζ ^ 4 := by decide

theorem conj_conj (x : Z5) : conj (conj x) = x := by
  ext <;> simp only [conj_a, conj_b, conj_c, conj_d] <;> ring

theorem sig2_sig2 (x : Z5) : sig2 (sig2 x) = conj x := by
  ext <;> simp only [conj_a, conj_b, conj_c, conj_d, sig2_a, sig2_b, sig2_c, sig2_d] <;> ring

theorem sig3_sig3 (x : Z5) : sig3 (sig3 x) = conj x := by
  ext <;> simp only [conj_a, conj_b, conj_c, conj_d, sig3_a, sig3_b, sig3_c, sig3_d] <;> ring

theorem sig2_sig3 (x : Z5) : sig2 (sig3 x) = x := by
  ext <;> simp only [sig2_a, sig2_b, sig2_c, sig2_d, sig3_a, sig3_b, sig3_c, sig3_d] <;> ring

theorem sig3_sig2 (x : Z5) : sig3 (sig2 x) = x := by
  ext <;> simp only [sig2_a, sig2_b, sig2_c, sig2_d, sig3_a, sig3_b, sig3_c, sig3_d] <;> ring

theorem sig2_conj (x : Z5) : sig2 (conj x) = sig3 x := by
  ext <;> simp only [conj_a, conj_b, conj_c, conj_d, sig2_a, sig2_b, sig2_c, sig2_d, sig3_a,
    sig3_b, sig3_c, sig3_d] <;> ring

theorem sig3_conj (x : Z5) : sig3 (conj x) = sig2 x := by
  ext <;> simp only [conj_a, conj_b, conj_c, conj_d, sig2_a, sig2_b, sig2_c, sig2_d, sig3_a,
    sig3_b, sig3_c, sig3_d] <;> ring

theorem conj_sig2 (x : Z5) : conj (sig2 x) = sig3 x := by
  ext <;> simp only [conj_a, conj_b, conj_c, conj_d, sig2_a, sig2_b, sig2_c, sig2_d, sig3_a,
    sig3_b, sig3_c, sig3_d] <;> ring

theorem conj_sig3 (x : Z5) : conj (sig3 x) = sig2 x := by
  ext <;> simp only [conj_a, conj_b, conj_c, conj_d, sig2_a, sig2_b, sig2_c, sig2_d, sig3_a,
    sig3_b, sig3_c, sig3_d] <;> ring

theorem conj_intCast (n : ℤ) : conj (n : Z5) = n := map_intCast conj n

/-! ### The norm -/

/-- `α · conj α = P + Qη`: the first quadratic form. -/
def P (x : Z5) : ℤ := x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 - (x.a * x.b + x.b * x.c + x.c * x.d)

/-- `α · conj α = P + Qη`: the second quadratic form. -/
def Q (x : Z5) : ℤ := (x.a * x.b + x.b * x.c + x.c * x.d) - (x.a * x.c + x.b * x.d + x.a * x.d)

/-- The norm: the product of the four conjugates, an integer quartic form in the components. -/
def Nm (x : Z5) : ℤ := P x ^ 2 + P x * Q x - Q x ^ 2

/-- The trace form `2P + Q`: half the sum of the four conjugates of `α · conj α`. -/
def Tr (x : Z5) : ℤ := 2 * P x + Q x

theorem mul_conj (x : Z5) : x * conj x = (P x : Z5) + (Q x : Z5) * η := by
  ext <;>
    simp only [P, Q, η, mul_a, mul_b, mul_c, mul_d, add_a, add_b, add_c, add_d, intCast_a,
      intCast_b, intCast_c, intCast_d, conj_a, conj_b, conj_c, conj_d] <;> ring

/-- **The norm is the product of the four conjugates.** -/
theorem Nm_eq (x : Z5) : (Nm x : Z5) = x * sig2 x * sig3 x * conj x := by
  ext <;>
    simp only [Nm, P, Q, mul_a, mul_b, mul_c, mul_d, intCast_a, intCast_b, intCast_c, intCast_d,
      conj_a, conj_b, conj_c, conj_d, sig2_a, sig2_b, sig2_c, sig2_d, sig3_a, sig3_b, sig3_c,
      sig3_d] <;> ring

/-- **The norm is multiplicative.** -/
theorem Nm_mul (x y : Z5) : Nm (x * y) = Nm x * Nm y := by
  simp only [Nm, P, Q, mul_a, mul_b, mul_c, mul_d]; ring

theorem Nm_zero : Nm 0 = 0 := by decide
theorem Nm_one : Nm 1 = 1 := by decide
theorem Nm_ζ : Nm ζ = 1 := by decide
theorem Nm_lam : Nm lam = 5 := by decide
theorem Nm_η : Nm η = 1 := by decide

theorem Nm_intCast (n : ℤ) : Nm (n : Z5) = n ^ 4 := by
  simp only [Nm, P, Q, intCast_a, intCast_b, intCast_c, intCast_d]; ring

theorem Nm_neg (x : Z5) : Nm (-x) = Nm x := by
  simp only [Nm, P, Q, neg_a, neg_b, neg_c, neg_d]; ring

theorem Nm_pow (x : Z5) (n : ℕ) : Nm (x ^ n) = Nm x ^ n := by
  induction n with
  | zero => simp [Nm_one]
  | succ n ih => rw [pow_succ, pow_succ, Nm_mul, ih]

theorem Nm_conj (x : Z5) : Nm (conj x) = Nm x := by
  simp only [Nm, P, Q, conj_a, conj_b, conj_c, conj_d]; ring

theorem Nm_sig2 (x : Z5) : Nm (sig2 x) = Nm x := by
  simp only [Nm, P, Q, sig2_a, sig2_b, sig2_c, sig2_d]; ring

theorem Nm_sig3 (x : Z5) : Nm (sig3 x) = Nm x := by
  simp only [Nm, P, Q, sig3_a, sig3_b, sig3_c, sig3_d]; ring

/-- `4·Nm = Tr² − 5Q²`. -/
theorem four_Nm (x : Z5) : 4 * Nm x = Tr x ^ 2 - 5 * Q x ^ 2 := by
  simp only [Nm, Tr]; ring

/-- The trace form in the components: `2·Tr = 5·Σaᵢ² − (Σaᵢ)²`. -/
theorem two_Tr (x : Z5) :
    2 * Tr x = 5 * (x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2) - (x.a + x.b + x.c + x.d) ^ 2 := by
  simp only [Tr, P, Q]; ring

/-- The trace form is a sum of squares: with a fifth component `0`, it is half the sum of the
squares of the ten differences. -/
theorem two_Tr' (x : Z5) :
    2 * Tr x = (x.a - x.b) ^ 2 + (x.a - x.c) ^ 2 + (x.a - x.d) ^ 2 + (x.b - x.c) ^ 2 +
      (x.b - x.d) ^ 2 + (x.c - x.d) ^ 2 + x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 := by
  simp only [Tr, P, Q]; ring

theorem Tr_nonneg (x : Z5) : 0 ≤ Tr x := by
  have := two_Tr' x
  nlinarith [sq_nonneg (x.a - x.b), sq_nonneg (x.a - x.c), sq_nonneg (x.a - x.d),
    sq_nonneg (x.b - x.c), sq_nonneg (x.b - x.d), sq_nonneg (x.c - x.d), sq_nonneg x.a,
    sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]

/-- **The inequality behind division with remainder**: `4·Nm ≤ Tr²`. Read with complex numbers:
the product of two positive numbers is at most the square of their mean. -/
theorem four_Nm_le (x : Z5) : 4 * Nm x ≤ Tr x ^ 2 := by
  have := four_Nm x
  nlinarith [sq_nonneg (Q x)]

/-- **The norm as a sum of squares**: `16·Nm = q₁² + 5q₂² + 5q₃² + 5q₄²`. -/
theorem sixteen_Nm (x : Z5) :
    16 * Nm x =
      (4 * x.a ^ 2 - 2 * x.a * (x.b + x.c + x.d) - x.b ^ 2 + 3 * x.b * (x.c + x.d) -
          (x.c + x.d) ^ 2) ^ 2 +
        5 * (2 * x.a * x.b - x.b ^ 2 - x.b * (x.c - x.d) + x.c ^ 2 - x.d ^ 2) ^ 2 +
        5 * (2 * x.a * (x.c - x.d) - x.b ^ 2 + x.b * (x.c + x.d) - x.c ^ 2 + x.d ^ 2) ^ 2 +
        5 * (x.b ^ 2 - x.b * (x.c - x.d) - (x.c - x.d) ^ 2) ^ 2 := by
  simp only [Nm, P, Q]; ring

/-- **The norm is never negative.** -/
theorem Nm_nonneg (x : Z5) : 0 ≤ Nm x := by
  have := sixteen_Nm x
  nlinarith [sq_nonneg (4 * x.a ^ 2 - 2 * x.a * (x.b + x.c + x.d) - x.b ^ 2 +
      3 * x.b * (x.c + x.d) - (x.c + x.d) ^ 2),
    sq_nonneg (2 * x.a * x.b - x.b ^ 2 - x.b * (x.c - x.d) + x.c ^ 2 - x.d ^ 2),
    sq_nonneg (2 * x.a * (x.c - x.d) - x.b ^ 2 + x.b * (x.c + x.d) - x.c ^ 2 + x.d ^ 2),
    sq_nonneg (x.b ^ 2 - x.b * (x.c - x.d) - (x.c - x.d) ^ 2)]

/-- The trace form vanishes only at zero. -/
theorem eq_zero_of_Tr_eq_zero {x : Z5} (h : Tr x = 0) : x = 0 := by
  have h2 := two_Tr' x
  rw [h, mul_zero] at h2
  have ha : x.a ^ 2 = 0 := by
    nlinarith [sq_nonneg (x.a - x.b), sq_nonneg (x.a - x.c), sq_nonneg (x.a - x.d),
      sq_nonneg (x.b - x.c), sq_nonneg (x.b - x.d), sq_nonneg (x.c - x.d), sq_nonneg x.a,
      sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]
  have hb : x.b ^ 2 = 0 := by
    nlinarith [sq_nonneg (x.a - x.b), sq_nonneg (x.a - x.c), sq_nonneg (x.a - x.d),
      sq_nonneg (x.b - x.c), sq_nonneg (x.b - x.d), sq_nonneg (x.c - x.d), sq_nonneg x.a,
      sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]
  have hc : x.c ^ 2 = 0 := by
    nlinarith [sq_nonneg (x.a - x.b), sq_nonneg (x.a - x.c), sq_nonneg (x.a - x.d),
      sq_nonneg (x.b - x.c), sq_nonneg (x.b - x.d), sq_nonneg (x.c - x.d), sq_nonneg x.a,
      sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]
  have hd : x.d ^ 2 = 0 := by
    nlinarith [sq_nonneg (x.a - x.b), sq_nonneg (x.a - x.c), sq_nonneg (x.a - x.d),
      sq_nonneg (x.b - x.c), sq_nonneg (x.b - x.d), sq_nonneg (x.c - x.d), sq_nonneg x.a,
      sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]
  ext
  · exact pow_eq_zero_iff two_ne_zero |>.mp ha
  · exact pow_eq_zero_iff two_ne_zero |>.mp hb
  · exact pow_eq_zero_iff two_ne_zero |>.mp hc
  · exact pow_eq_zero_iff two_ne_zero |>.mp hd

/-- **The norm vanishes only at zero.** From `4·Nm = Tr² − 5Q²`: `Tr² = 5Q²` forces `Q = 0`
(descent, `Fermat.Five.Plain.sq_eq_five_mul_sq`), then `Tr = 0`, a sum of squares. -/
theorem Nm_eq_zero {x : Z5} : Nm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 := four_Nm x
    rw [h, mul_zero] at h4
    have hQ : Q x = 0 := Fermat.Five.Plain.sq_eq_five_mul_sq _ (Tr x) (Q x) rfl (by linarith)
    rw [hQ] at h4
    have hT : Tr x ^ 2 = 0 := by linarith
    exact eq_zero_of_Tr_eq_zero (pow_eq_zero_iff two_ne_zero |>.mp hT)
  · rintro rfl
    exact Nm_zero

theorem Nm_pos {x : Z5} (hx : x ≠ 0) : 0 < Nm x :=
  lt_of_le_of_ne (Nm_nonneg x) (fun h => hx (Nm_eq_zero.mp h.symm))

/-! ### No zero divisors; units -/

instance : Nontrivial Z5 := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors Z5 where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have h1 : Nm x * Nm y = 0 := by rw [← Nm_mul, h, Nm_zero]
    rcases Int.mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl (Nm_eq_zero.mp h2)
    · exact Or.inr (Nm_eq_zero.mp h2)

instance : IsDomain Z5 := NoZeroDivisors.to_isDomain Z5

/-- **A number has an inverse exactly when its norm is 1.** -/
theorem isUnit_iff {x : Z5} : IsUnit x ↔ Nm x = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : Nm (u : Z5) * Nm ((u⁻¹ : Z5ˣ) : Z5) = 1 := by
      rw [← Nm_mul, Units.mul_inv, Nm_one]
    exact Int.eq_one_of_mul_eq_one_right (Nm_nonneg _) h1
  · intro h
    refine IsUnit.of_mul_eq_one (sig2 x * sig3 x * conj x) ?_
    have := Nm_eq x
    rw [h] at this
    rw [← mul_assoc, ← mul_assoc, ← this]
    rfl

theorem Nm_dvd {x y : Z5} (h : x ∣ y) : Nm x ∣ Nm y := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨Nm z, Nm_mul x z⟩

/-- An integer divides a number exactly when it divides each component. -/
theorem intCast_dvd_iff {n : ℤ} {x : Z5} :
    (n : Z5) ∣ x ↔ n ∣ x.a ∧ n ∣ x.b ∧ n ∣ x.c ∧ n ∣ x.d := by
  constructor
  · rintro ⟨y, rfl⟩
    simp only [mul_a, mul_b, mul_c, mul_d, intCast_a, intCast_b, intCast_c, intCast_d]
    refine ⟨⟨y.a, by ring⟩, ⟨y.b, by ring⟩, ⟨y.c, by ring⟩, ⟨y.d, by ring⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    refine ⟨⟨a, b, c, d⟩, ?_⟩
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d, intCast_a, intCast_b, intCast_c, intCast_d]
    · rw [ha]; ring
    · rw [hb]; ring
    · rw [hc]; ring
    · rw [hd]; ring

end Z5

end Fermat.Zeta5
