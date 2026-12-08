import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Units
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Numbers with three whole-number components (the real numbers at 7)

A number of this file is three integers `(a, b, c)`, read as `a·t₁ + b·t₂ + c·t₃`, where
`t_k = ζ^k + ζ^(−k)` for a 7th root of unity `ζ`. Neither `ζ` nor any real or complex number
appears below: a number *is* the triple, and the only thing taken from that reading is the rule
for multiplying two triples,

    t₁² = (−2, −1, −2)    t₂² = (−2, −2, −1)    t₃² = (−1, −2, −2)
    t₁t₂ = (1, 0, 1)      t₁t₃ = (0, 1, 1)      t₂t₃ = (1, 1, 0).

Since `t₁ + t₂ + t₃ = −1`, **the number one is the triple `(−1, −1, −1)`**, and the whole number
`k` is `(−k, −k, −k)` (`intCast_a`, `intCast_b`, `intCast_c`). Everything here is built from whole
numbers only: `ℤ`, `ℕ` and the structure `R3`. No real numbers, no number fields, no polynomials.

## What is in this file

* The type `R3` and its arithmetic, with a `CommRing` instance in which every axiom is an identity
  between integer polynomials (`ring` on each of the three components).
* The conjugation `sh (a, b, c) = (c, a, b)` (it is `ζ ↦ ζ²`), a ring homomorphism with
  `sh³ = id`.
* The form `T x = 5(a² + b² + c²) − 4(ab + bc + ca)`. It is never negative, vanishes only at
  zero, and is "the trace of the square": `x² + sh (x²) + sh (sh (x²)) = T x` (`tr_sq`).
* The norm `Nm x`, an integer cubic form: `x · sh x · sh (sh x) = Nm x` (`mul_sh_sh`). It is
  multiplicative (`Nm_mul`) and can be negative: `Nm (−x) = −Nm x`.
* `Nm x = 0` only for `x = 0` (`Nm_eq_zero_iff`), by descent: an even norm forces three even
  components (`even_of_even_Nm`), and halving divides the norm by 8. Hence no zero divisors.
* Units are the numbers of norm `±1` (`isUnit_iff_Nm`); a whole number divides a triple exactly
  when it divides the three components (`intCast_dvd_iff`).
* **The inequality of the means** `27·Nm² ≤ T³` (`amgm`), from the identity

      2·(T(x)³ − 27·Nm(x)²) = T(x)·T(A − sh A) + 6·T(x·(sh A − sh (sh A))),   A = x²,

  which is `(A+B+C)³ − 27ABC = (A+B+C)·½Σ(A−B)² + 3·ΣA(B−C)²` for the three conjugates `A, B, C`
  of `x²`, each sum being again a trace of a square.

All of this is classical: in the usual language these are the integers of the real cubic field
of conductor 7, with its norm form and trace form. The formulas were computed with PARI/GP and
`experiments/path_u_three.py` and are proved here.
-/

namespace Fermat.Seven.Triple

/-- A number `a·t₁ + b·t₂ + c·t₃`: three integers. -/
@[ext]
structure R3 where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

instance : Zero R3 := ⟨⟨0, 0, 0⟩⟩
/-- One is `−t₁ − t₂ − t₃`. -/
instance : One R3 := ⟨⟨-1, -1, -1⟩⟩
instance : Add R3 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg R3 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Sub R3 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩

/-- The product, from the table of the products `t_i t_j`. -/
instance : Mul R3 := ⟨fun x y =>
  ⟨-2 * (x.a * y.a) - 2 * (x.b * y.b) - x.c * y.c + (x.a * y.b + x.b * y.a) +
      (x.b * y.c + x.c * y.b),
   -(x.a * y.a) - 2 * (x.b * y.b) - 2 * (x.c * y.c) + (x.a * y.c + x.c * y.a) +
      (x.b * y.c + x.c * y.b),
   -2 * (x.a * y.a) - x.b * y.b - 2 * (x.c * y.c) + (x.a * y.b + x.b * y.a) +
      (x.a * y.c + x.c * y.a)⟩⟩

/-- The whole number `n` is the triple `(−n, −n, −n)`. -/
instance : NatCast R3 := ⟨fun n => ⟨-(n : ℤ), -(n : ℤ), -(n : ℤ)⟩⟩
/-- The whole number `n` is the triple `(−n, −n, −n)`. -/
instance : IntCast R3 := ⟨fun n => ⟨-n, -n, -n⟩⟩

@[simp] theorem zero_a : (0 : R3).a = 0 := rfl
@[simp] theorem zero_b : (0 : R3).b = 0 := rfl
@[simp] theorem zero_c : (0 : R3).c = 0 := rfl
@[simp] theorem one_a : (1 : R3).a = -1 := rfl
@[simp] theorem one_b : (1 : R3).b = -1 := rfl
@[simp] theorem one_c : (1 : R3).c = -1 := rfl
@[simp] theorem add_a (x y : R3) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : R3) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : R3) : (x + y).c = x.c + y.c := rfl
@[simp] theorem neg_a (x : R3) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : R3) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : R3) : (-x).c = -x.c := rfl
@[simp] theorem sub_a (x y : R3) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : R3) : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_c (x y : R3) : (x - y).c = x.c - y.c := rfl
@[simp] theorem mul_a (x y : R3) :
    (x * y).a = -2 * (x.a * y.a) - 2 * (x.b * y.b) - x.c * y.c + (x.a * y.b + x.b * y.a) +
      (x.b * y.c + x.c * y.b) := rfl
@[simp] theorem mul_b (x y : R3) :
    (x * y).b = -(x.a * y.a) - 2 * (x.b * y.b) - 2 * (x.c * y.c) + (x.a * y.c + x.c * y.a) +
      (x.b * y.c + x.c * y.b) := rfl
@[simp] theorem mul_c (x y : R3) :
    (x * y).c = -2 * (x.a * y.a) - x.b * y.b - 2 * (x.c * y.c) + (x.a * y.b + x.b * y.a) +
      (x.a * y.c + x.c * y.a) := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : R3).a = -(n : ℤ) := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : R3).b = -(n : ℤ) := rfl
@[simp] theorem natCast_c (n : ℕ) : (n : R3).c = -(n : ℤ) := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : R3).a = -n := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : R3).b = -n := rfl
@[simp] theorem intCast_c (n : ℤ) : (n : R3).c = -n := rfl

/-- Reduce an identity between numbers to three identities between integers. -/
macro "r3_ext" : tactic =>
  `(tactic| (ext <;>
    simp only [zero_a, zero_b, zero_c, one_a, one_b, one_c, add_a, add_b, add_c, neg_a, neg_b,
      neg_c, sub_a, sub_b, sub_c, mul_a, mul_b, mul_c, natCast_a, natCast_b, natCast_c,
      intCast_a, intCast_b, intCast_c]))

instance : CommRing R3 where
  add_assoc x y z := by r3_ext <;> ring
  zero_add x := by r3_ext <;> ring
  add_zero x := by r3_ext <;> ring
  add_comm x y := by r3_ext <;> ring
  neg_add_cancel x := by r3_ext <;> ring
  sub_eq_add_neg x y := by r3_ext <;> ring
  left_distrib x y z := by r3_ext <;> ring
  right_distrib x y z := by r3_ext <;> ring
  zero_mul x := by r3_ext <;> ring
  mul_zero x := by r3_ext <;> ring
  mul_assoc x y z := by r3_ext <;> ring
  one_mul x := by r3_ext <;> ring
  mul_one x := by r3_ext <;> ring
  mul_comm x y := by r3_ext <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := rfl
  natCast_succ n := by r3_ext <;> push_cast <;> ring
  intCast_ofNat n := rfl
  intCast_negSucc n := rfl

@[simp] theorem ofNat_a (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R3).a = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_b (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R3).b = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_c (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R3).c = -OfNat.ofNat n := rfl

/-- Reduce an identity between numbers to three identities between integers, unfolding numerals
and powers as well, and prove them by `ring`. -/
macro "r3" : tactic =>
  `(tactic| (ext <;>
    simp only [pow_succ, pow_zero, zero_a, zero_b, zero_c, one_a, one_b, one_c, add_a, add_b,
      add_c, neg_a, neg_b, neg_c, sub_a, sub_b, sub_c, mul_a, mul_b, mul_c, natCast_a, natCast_b,
      natCast_c, intCast_a, intCast_b, intCast_c, ofNat_a, ofNat_b, ofNat_c] <;> ring))

/-- **Multiplying by a whole number multiplies the three components.** (The whole number `m` is
the triple `(−m, −m, −m)`, so this is a statement about the rule of multiplication.) -/
theorem intCast_mul (m : ℤ) (x : R3) : (m : R3) * x = ⟨m * x.a, m * x.b, m * x.c⟩ := by r3

@[simp] theorem intCast_mul_a (m : ℤ) (x : R3) : ((m : R3) * x).a = m * x.a := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_b (m : ℤ) (x : R3) : ((m : R3) * x).b = m * x.b := by
  rw [intCast_mul]
@[simp] theorem intCast_mul_c (m : ℤ) (x : R3) : ((m : R3) * x).c = m * x.c := by
  rw [intCast_mul]

/-! ### The special numbers -/

/-- `t₁ = ζ + ζ⁻¹`. -/
def t1 : R3 := ⟨1, 0, 0⟩
/-- `t₂ = ζ² + ζ⁻²`. -/
def t2 : R3 := ⟨0, 1, 0⟩
/-- `t₃ = ζ³ + ζ⁻³`. -/
def t3 : R3 := ⟨0, 0, 1⟩

theorem t1_sq : t1 * t1 = ⟨-2, -1, -2⟩ := by decide
theorem t2_sq : t2 * t2 = ⟨-2, -2, -1⟩ := by decide
theorem t3_sq : t3 * t3 = ⟨-1, -2, -2⟩ := by decide
theorem t1_mul_t2 : t1 * t2 = ⟨1, 0, 1⟩ := by decide
theorem t1_mul_t3 : t1 * t3 = ⟨0, 1, 1⟩ := by decide
theorem t2_mul_t3 : t2 * t3 = ⟨1, 1, 0⟩ := by decide
theorem t1_add_t2_add_t3 : t1 + t2 + t3 = -1 := by decide
theorem t1_mul_t2_mul_t3 : t1 * t2 * t3 = 1 := by decide

/-- Every number is `a·t₁ + b·t₂ + c·t₃`. -/
theorem eq_components (x : R3) : x = (x.a : R3) * t1 + (x.b : R3) * t2 + (x.c : R3) * t3 := by
  simp only [t1, t2, t3]; r3

/-! ### The conjugation -/

/-- The conjugation `ζ ↦ ζ²`: the cyclic shift `(a, b, c) ↦ (c, a, b)`. -/
def sh : R3 →+* R3 where
  toFun x := ⟨x.c, x.a, x.b⟩
  map_one' := by decide
  map_zero' := by decide
  map_add' x y := by r3
  map_mul' x y := by r3

@[simp] theorem sh_a (x : R3) : (sh x).a = x.c := rfl
@[simp] theorem sh_b (x : R3) : (sh x).b = x.a := rfl
@[simp] theorem sh_c (x : R3) : (sh x).c = x.b := rfl

theorem sh_t1 : sh t1 = t2 := by decide
theorem sh_t2 : sh t2 = t3 := by decide
theorem sh_t3 : sh t3 = t1 := by decide

theorem sh_sh_sh (x : R3) : sh (sh (sh x)) = x := rfl

theorem sh_intCast (n : ℤ) : sh (n : R3) = n := map_intCast sh n

theorem sh_injective : Function.Injective sh := by
  intro x y h
  have := congrArg (fun z => sh (sh z)) h
  simpa only [sh_sh_sh] using this

/-! ### The trace form -/

/-- The sum of the squares of the three conjugates, as a form in the components. -/
def T (x : R3) : ℤ := 5 * (x.a ^ 2 + x.b ^ 2 + x.c ^ 2) - 4 * (x.a * x.b + x.b * x.c + x.c * x.a)

/-- The trace form as a sum of squares. -/
theorem T_eq (x : R3) :
    T x = x.a ^ 2 + x.b ^ 2 + x.c ^ 2 +
      2 * ((x.a - x.b) ^ 2 + (x.b - x.c) ^ 2 + (x.c - x.a) ^ 2) := by
  simp only [T]; ring

theorem T_nonneg (x : R3) : 0 ≤ T x := by
  rw [T_eq]; positivity

theorem T_zero : T 0 = 0 := by decide
theorem T_one : T 1 = 3 := by decide

/-- The trace form vanishes only at zero. -/
theorem T_eq_zero_iff (x : R3) : T x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [T_eq] at h
    have ha : x.a ^ 2 = 0 := by
      nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg (x.a - x.b),
        sq_nonneg (x.b - x.c), sq_nonneg (x.c - x.a)]
    have hb : x.b ^ 2 = 0 := by
      nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg (x.a - x.b),
        sq_nonneg (x.b - x.c), sq_nonneg (x.c - x.a)]
    have hc : x.c ^ 2 = 0 := by
      nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg (x.a - x.b),
        sq_nonneg (x.b - x.c), sq_nonneg (x.c - x.a)]
    ext
    · exact pow_eq_zero_iff two_ne_zero |>.mp ha
    · exact pow_eq_zero_iff two_ne_zero |>.mp hb
    · exact pow_eq_zero_iff two_ne_zero |>.mp hc
  · rintro rfl
    exact T_zero

theorem T_pos {x : R3} (hx : x ≠ 0) : 0 < T x :=
  lt_of_le_of_ne (T_nonneg x) (fun h => hx ((T_eq_zero_iff x).mp h.symm))

theorem T_sh (x : R3) : T (sh x) = T x := by
  simp only [T, sh_a, sh_b, sh_c]; ring

theorem T_neg (x : R3) : T (-x) = T x := by
  simp only [T, neg_a, neg_b, neg_c]; ring

theorem T_intCast (n : ℤ) : T (n : R3) = 3 * n ^ 2 := by
  simp only [T, intCast_a, intCast_b, intCast_c]; ring

theorem T_intCast_mul (m : ℤ) (x : R3) : T ((m : R3) * x) = m ^ 2 * T x := by
  simp only [T, intCast_mul_a, intCast_mul_b, intCast_mul_c]; ring

/-- **The form `T` is the trace of the square**: `x² + sh (x²) + sh (sh (x²)) = T x`. -/
theorem tr_sq (x : R3) : x * x + sh (x * x) + sh (sh (x * x)) = ((T x : ℤ) : R3) := by
  ext <;> simp only [T, add_a, add_b, add_c, sh_a, sh_b, sh_c, mul_a, mul_b, mul_c, intCast_a,
    intCast_b, intCast_c] <;> ring

/-! ### The norm -/

/-- The norm: the product of the three conjugates, an integer cubic form in the components. -/
def Nm (x : R3) : ℤ :=
  x.a ^ 3 + x.b ^ 3 + x.c ^ 3 + 3 * (x.a ^ 2 * x.b + x.b ^ 2 * x.c + x.c ^ 2 * x.a) -
    4 * (x.a ^ 2 * x.c + x.b ^ 2 * x.a + x.c ^ 2 * x.b) - x.a * x.b * x.c

/-- **The norm is the product of the three conjugates.** -/
theorem mul_sh_sh (x : R3) : x * sh x * sh (sh x) = ((Nm x : ℤ) : R3) := by
  ext <;> simp only [Nm, sh_a, sh_b, sh_c, mul_a, mul_b, mul_c, intCast_a, intCast_b,
    intCast_c] <;> ring

/-- **The norm is multiplicative.** -/
theorem Nm_mul (x y : R3) : Nm (x * y) = Nm x * Nm y := by
  simp only [Nm, mul_a, mul_b, mul_c]; ring

theorem Nm_zero : Nm 0 = 0 := by decide
theorem Nm_one : Nm 1 = 1 := by decide
theorem Nm_t1 : Nm t1 = 1 := by decide
theorem Nm_t2 : Nm t2 = 1 := by decide
theorem Nm_t3 : Nm t3 = 1 := by decide

theorem Nm_sh (x : R3) : Nm (sh x) = Nm x := by
  simp only [Nm, sh_a, sh_b, sh_c]; ring

theorem Nm_intCast (n : ℤ) : Nm (n : R3) = n ^ 3 := by
  simp only [Nm, intCast_a, intCast_b, intCast_c]; ring

/-- The norm is a cubic form: it changes sign with its argument. -/
theorem Nm_neg (x : R3) : Nm (-x) = -Nm x := by
  simp only [Nm, neg_a, neg_b, neg_c]; ring

theorem Nm_intCast_mul (m : ℤ) (x : R3) : Nm ((m : R3) * x) = m ^ 3 * Nm x := by
  rw [Nm_mul, Nm_intCast]

theorem Nm_pow (x : R3) (n : ℕ) : Nm (x ^ n) = Nm x ^ n := by
  induction n with
  | zero => simp [Nm_one]
  | succ n ih => rw [pow_succ, pow_succ, Nm_mul, ih]

theorem Nm_dvd {x y : R3} (h : x ∣ y) : Nm x ∣ Nm y := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨Nm z, Nm_mul x z⟩

/-- The product of the other two conjugates: `x · adj x = Nm x`. -/
def adj (x : R3) : R3 := sh x * sh (sh x)

theorem mul_adj (x : R3) : x * adj x = ((Nm x : ℤ) : R3) := by
  rw [← mul_sh_sh, adj, mul_assoc]

theorem Nm_adj (x : R3) : Nm (adj x) = Nm x ^ 2 := by
  rw [adj, Nm_mul, Nm_sh, Nm_sh, Nm_sh]; ring

/-! ### The norm vanishes only at zero -/

/-- **An even norm forces three even components**: modulo 2 the norm is
`1 + (1 + a)(1 + b)(1 + c)`. -/
theorem even_of_even_Nm {x : R3} (h : Even (Nm x)) : Even x.a ∧ Even x.b ∧ Even x.c := by
  have h3 : ¬ Even (3 : ℤ) := by decide
  have h4 : Even (4 : ℤ) := by decide
  by_cases ha : Even x.a <;> by_cases hb : Even x.b <;> by_cases hc : Even x.c <;>
    simp [Nm, Int.even_add, Int.even_sub, Int.even_mul, Int.even_pow, ha, hb, hc, h3, h4] at h ⊢

/-- Descent: a triple of norm zero has three even components, and its half has norm zero. -/
theorem eq_zero_of_Nm_eq_zero_aux (n : ℕ) : ∀ x : R3, T x ≤ n → Nm x = 0 → x = 0 := by
  induction n with
  | zero =>
    intro x hT _
    exact (T_eq_zero_iff x).mp (le_antisymm (by exact_mod_cast hT) (T_nonneg x))
  | succ n ih =>
    intro x hT hN
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := even_of_even_Nm (x := x) (by rw [hN]; exact Even.zero)
    have hx : x = (2 : ℤ) * (⟨a, b, c⟩ : R3) := by
      rw [intCast_mul]; ext <;> simp only <;> omega
    have hN' : Nm (⟨a, b, c⟩ : R3) = 0 := by
      have h8 : Nm x = 2 ^ 3 * Nm (⟨a, b, c⟩ : R3) := by rw [hx, Nm_intCast_mul]
      omega
    have hT' : T x = 2 ^ 2 * T (⟨a, b, c⟩ : R3) := by rw [hx, T_intCast_mul]
    have h0 := T_nonneg (⟨a, b, c⟩ : R3)
    have hy : (⟨a, b, c⟩ : R3) = 0 := by
      refine ih _ ?_ hN'
      push_cast at hT
      by_cases hz : T (⟨a, b, c⟩ : R3) = 0
      · rw [hz]; positivity
      · omega
    rw [hx, hy, mul_zero]

/-- **The norm vanishes only at zero.** -/
theorem Nm_eq_zero_iff (x : R3) : Nm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact eq_zero_of_Nm_eq_zero_aux (T x).toNat x (by have := T_nonneg x; omega) h
  · rintro rfl
    exact Nm_zero

theorem Nm_ne_zero {x : R3} (hx : x ≠ 0) : Nm x ≠ 0 := fun h => hx ((Nm_eq_zero_iff x).mp h)

/-! ### No zero divisors; whole numbers; units -/

instance : Nontrivial R3 := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors R3 where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have h1 : Nm x * Nm y = 0 := by rw [← Nm_mul, h, Nm_zero]
    rcases Int.mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl ((Nm_eq_zero_iff x).mp h2)
    · exact Or.inr ((Nm_eq_zero_iff y).mp h2)

instance : IsDomain R3 := NoZeroDivisors.to_isDomain R3

/-- Different whole numbers are different triples. -/
instance : CharZero R3 where
  cast_injective m n h := by
    have := congrArg R3.a h
    simp only [natCast_a] at this
    omega

theorem intCast_injective : Function.Injective (Int.cast : ℤ → R3) := by
  intro m n h
  have := congrArg R3.a h
  simp only [intCast_a] at this
  omega

/-- A whole number divides a number exactly when it divides each component. -/
theorem intCast_dvd_iff (m : ℤ) (x : R3) : (m : R3) ∣ x ↔ m ∣ x.a ∧ m ∣ x.b ∧ m ∣ x.c := by
  constructor
  · rintro ⟨y, rfl⟩
    simp only [intCast_mul_a, intCast_mul_b, intCast_mul_c]
    exact ⟨⟨y.a, rfl⟩, ⟨y.b, rfl⟩, ⟨y.c, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    refine ⟨⟨a, b, c⟩, ?_⟩
    rw [intCast_mul]
    ext
    · exact ha
    · exact hb
    · exact hc

theorem seven_dvd_iff (x : R3) : (7 : R3) ∣ x ↔ (7 : ℤ) ∣ x.a ∧ (7 : ℤ) ∣ x.b ∧ (7 : ℤ) ∣ x.c := by
  have h := intCast_dvd_iff 7 x
  rwa [Int.cast_ofNat] at h

/-- **A number has an inverse exactly when its norm is `1` or `−1`.** -/
theorem isUnit_iff_Nm (x : R3) : IsUnit x ↔ Nm x = 1 ∨ Nm x = -1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : Nm (u : R3) * Nm ((u⁻¹ : R3ˣ) : R3) = 1 := by
      rw [← Nm_mul, Units.mul_inv, Nm_one]
    exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h1)
  · intro h
    have e := mul_adj x
    rcases h with h | h
    · refine IsUnit.of_mul_eq_one (adj x) ?_
      rw [e, h, Int.cast_one]
    · refine IsUnit.of_mul_eq_one (-adj x) ?_
      rw [mul_neg, e, h, Int.cast_neg, Int.cast_one, neg_neg]

/-! ### The inequality of the means -/

/-- The identity behind the inequality of the means. With `A = x²` and its conjugates `B`, `C`:
`(A+B+C)³ − 27ABC = (A+B+C)·½[(A−B)² + (B−C)² + (C−A)²] + 3[A(B−C)² + B(C−A)² + C(A−B)²]`,
and each bracket is the trace of a square. -/
theorem amgm_identity (x : R3) :
    2 * (T x ^ 3 - 27 * Nm x ^ 2) =
      T x * T (x * x - sh (x * x)) + 6 * T (x * (sh (x * x) - sh (sh (x * x)))) := by
  simp only [T, Nm, sub_a, sub_b, sub_c, sh_a, sh_b, sh_c, mul_a, mul_b, mul_c]; ring

/-- **The inequality of the means**: `27·Nm² ≤ T³`. Read with real numbers: the product of the
squares of the three conjugates is at most the cube of their mean. -/
theorem amgm (x : R3) : 27 * Nm x ^ 2 ≤ T x ^ 3 := by
  have h := amgm_identity x
  have h1 := mul_nonneg (T_nonneg x) (T_nonneg (x * x - sh (x * x)))
  have h2 := T_nonneg (x * (sh (x * x) - sh (sh (x * x))))
  linarith

/-- A number with `T < 3m²` has `Nm² < m⁶`. -/
theorem Nm_sq_lt {y : R3} {m : ℤ} (h : T y < 3 * m ^ 2) : Nm y ^ 2 < m ^ 6 := by
  have h1 : T y ^ 3 < (3 * m ^ 2) ^ 3 := pow_lt_pow_left₀ h (T_nonneg y) (by norm_num)
  have h2 := amgm y
  nlinarith

/-- A number with `T < 3m²` has `|Nm| < m³`. -/
theorem abs_Nm_lt {y : R3} {m : ℤ} (hm : 0 < m) (h : T y < 3 * m ^ 2) : |Nm y| < m ^ 3 := by
  have h1 : Nm y ^ 2 < (m ^ 3) ^ 2 := by
    have := Nm_sq_lt h
    calc Nm y ^ 2 < m ^ 6 := this
      _ = (m ^ 3) ^ 2 := by ring
  have h2 := sq_lt_sq.mp h1
  rwa [abs_of_pos (by positivity : (0 : ℤ) < m ^ 3)] at h2

end Fermat.Seven.Triple

#print axioms Fermat.Seven.Triple.amgm
#print axioms Fermat.Seven.Triple.Nm_eq_zero_iff
