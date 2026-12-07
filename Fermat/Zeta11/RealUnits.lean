import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Units
import Mathlib.Data.Int.Lemmas
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The units of the real numbers built from an 11th root of unity

Let `ζ` be an 11th root of unity and `t_k = ζ^k + ζ^(-k)`, `k = 1..5`. The whole-number
combinations `x₁t₁ + … + x₅t₅` are the numbers of the ten-component system that do not change
under `ζ ↦ ζ⁻¹` (the "real" ones). A number of this file is the five integers `(x₁, …, x₅)`,
with the rule for multiplying two quintuples that follows from

    t_i · t_j = t_(i+j) + t_(i−j),    t₀ = 2,   t_(−k) = t_k = t_(11−k),   t₁ + … + t₅ = −1.

Nothing else is assumed about `ζ`: there is no complex or real number here, only quintuples of
integers. In particular `1 = (−1, −1, −1, −1, −1)`.

## What is proved

**`R5.real_unit_eq`: every number of this ring that has an inverse is
`± η₂^a · η₃^b · η₄^c · η₅^d`** with integers `a, b, c, d`, where

    η₂ = t₁,   η₃ = 1 + t₂,   η₄ = t₁ + t₃,   η₅ = 1 + t₂ + t₄

are four explicit numbers with explicit inverses (`R5.e2 … R5.e5`).

For this one ring that is the content of Dirichlet's unit theorem together with the statement
that the four known units generate everything (classically: Kummer's "the index of the known
units is the class number of the real numbers", and that class number is 1). Neither is used.
The argument is a reduction against a finite set of units. It is classical in spirit (Dirichlet;
Voronoi-type reduction): the units have a bounded fundamental region, and dividing by finitely
many fixed units reaches it. What replaces the logarithms and real values of the classical proofs
is one identity between integer polynomials. The mathematics is written out in
`notes/UNITS11.md`, section 2.3.

## How

* `R5`, the quintuples, with a `CommRing` instance; every ring law is an identity between integer
  polynomials, proved here by `ring` on the five components.
* `R5.tau`, the substitution `ζ ↦ ζ²` (`t_k ↦ t_(2k)`, a permutation of the five components), a
  ring homomorphism; its iterates `tau^[d]`, `d = 0..4`, are the five substitutions of this ring.
* `R5.T x = 11·Σ x_k² − 2·(Σ x_k)²`, a positive integer form: `T x ≥ 0`, `T x = 0` only for
  `x = 0`, `T (tau x) = T x`, `T 1 = 5`. (Read with real numbers, `T x` is the sum of the squares
  of the five real values of `x`; that reading is not used.)
* **The identity** `R5.T_identity`: for all quintuples `u`, `y`,

      64000·T(uy) = 640·T(u)·T(y)
                    + Σ_{i=1..4} k_i · Σ_{j=0..4} [T(u·s_i^(j)) − T(u)] · T(v_i^(j)·y)
                    + 495·T(uy) + 152·T(u·y^(1)) + 9·T(u·y^(2)) + 31·T(u·y^(3)) + 53·T(u·y^(4))

  with `k = (6, 1, 23, 42)`, four units `s_i` and two numbers `v₁ = v₂`, `v₃ = v₄`; `x^(j)` is
  `tau^[j] x`. It is an identity between integer polynomials in the ten components of `u`, `y`,
  proved by `ring`.
* **The bound** `R5.T_mul_T_le`: if `u·w = 1` and none of the twenty units `s_i^(j)`
  (`R5.redUnits`) lowers `T(u)`, every term on the right is `≥ 0`, so
  `64000·5 ≥ 640·T(u)·T(w) + 495·5`, that is `T(u)·T(w) ≤ 496 < 23²`. So `T(u) ≤ 22` or
  `T(w) ≤ 22`.
* **The finite list** `R5.small_cases`: `T x ≤ 22` forces every component into `[−2, 2]`
  (`R5.abs_le_two`), and among those 3125 quintuples the ones with `T ≤ 22` are: `0`; 72
  quintuples with `T ∈ {5, 9, 12, 14, 15, 16}`, each of them `±` a product of powers of the `η`
  with exponents of absolute value at most 2 (`R5.smallTable`); `±2`; and 20 quintuples with
  component sum 0. The last two kinds have no inverse: `2w` has even components, and the sum of
  the components of `xw` is `2·(Σx)(Σw) − 11·(Σ x_k w_k)` (`R5.csum_mul`), which is never `−5`
  when `11 ∣ Σx`.
* **The descent** `R5.known_of_T_le`: induction on `T(u)`. If one of the twenty units lowers `T`,
  multiply by it and use the induction; if not, `u` or its inverse is on the list.

The closed computations (the two tables and the box of 3125 quintuples) are checked by the
kernel with `decide +kernel`. The data blocks are printed by
`experiments/path_p_lean_units.py`; the identity and its multipliers were found with
`experiments/path_p_reduce.py`. The packaging of the reduction as one identity between values of
`T` was worked out in this project and has not been compared with the literature.
-/

namespace Fermat.Zeta11

/-- A real number `x₁t₁ + … + x₅t₅` (`t_k = ζ^k + ζ^(-k)`): five integers. -/
@[ext]
structure R5 where
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ
  x5 : ℤ
deriving DecidableEq

namespace R5

/-! ### The ring -/

instance : Zero R5 := ⟨⟨0, 0, 0, 0, 0⟩⟩
/-- `1 = −(t₁ + … + t₅)`. -/
instance : One R5 := ⟨⟨-1, -1, -1, -1, -1⟩⟩
instance : Add R5 := ⟨fun x y => ⟨x.x1 + y.x1, x.x2 + y.x2, x.x3 + y.x3, x.x4 + y.x4, x.x5 + y.x5⟩⟩
instance : Neg R5 := ⟨fun x => ⟨-x.x1, -x.x2, -x.x3, -x.x4, -x.x5⟩⟩
instance : Sub R5 := ⟨fun x y => ⟨x.x1 - y.x1, x.x2 - y.x2, x.x3 - y.x3, x.x4 - y.x4, x.x5 - y.x5⟩⟩

/-- The product, from `t_i·t_j = t_(i+j) + t_(i−j)` with `t₀ = 2 = −2(t₁ + … + t₅)`,
`t_(−k) = t_k = t_(11−k)`. -/
instance : Mul R5 := ⟨fun x y =>
  ⟨-2 * x.x1 * y.x1 + x.x1 * y.x2 + x.x2 * y.x1 - 2 * x.x2 * y.x2 + x.x2 * y.x3 + x.x3 * y.x2
     - 2 * x.x3 * y.x3 + x.x3 * y.x4 + x.x4 * y.x3 - 2 * x.x4 * y.x4 + x.x4 * y.x5 + x.x5 * y.x4
     - x.x5 * y.x5,
   -x.x1 * y.x1 + x.x1 * y.x3 - 2 * x.x2 * y.x2 + x.x2 * y.x4 + x.x3 * y.x1 - 2 * x.x3 * y.x3
     + x.x3 * y.x5 + x.x4 * y.x2 - 2 * x.x4 * y.x4 + x.x4 * y.x5 + x.x5 * y.x3 + x.x5 * y.x4
     - 2 * x.x5 * y.x5,
   -2 * x.x1 * y.x1 + x.x1 * y.x2 + x.x1 * y.x4 + x.x2 * y.x1 - 2 * x.x2 * y.x2 + x.x2 * y.x5
     - 2 * x.x3 * y.x3 + x.x3 * y.x5 + x.x4 * y.x1 - x.x4 * y.x4 + x.x5 * y.x2 + x.x5 * y.x3
     - 2 * x.x5 * y.x5,
   -2 * x.x1 * y.x1 + x.x1 * y.x3 + x.x1 * y.x5 - x.x2 * y.x2 + x.x2 * y.x5 + x.x3 * y.x1
     - 2 * x.x3 * y.x3 + x.x3 * y.x4 + x.x4 * y.x3 - 2 * x.x4 * y.x4 + x.x5 * y.x1 + x.x5 * y.x2
     - 2 * x.x5 * y.x5,
   -2 * x.x1 * y.x1 + x.x1 * y.x4 + x.x1 * y.x5 - 2 * x.x2 * y.x2 + x.x2 * y.x3 + x.x2 * y.x4
     + x.x3 * y.x2 - x.x3 * y.x3 + x.x4 * y.x1 + x.x4 * y.x2 - 2 * x.x4 * y.x4 + x.x5 * y.x1
     - 2 * x.x5 * y.x5⟩⟩

/-- The whole number `n` is `n·1 = (−n, −n, −n, −n, −n)`. -/
instance : NatCast R5 := ⟨fun n => ⟨-n, -n, -n, -n, -n⟩⟩
instance : IntCast R5 := ⟨fun n => ⟨-n, -n, -n, -n, -n⟩⟩

@[simp] theorem zero_x1 : (0 : R5).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : R5).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : R5).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : R5).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : R5).x5 = 0 := rfl
@[simp] theorem one_x1 : (1 : R5).x1 = -1 := rfl
@[simp] theorem one_x2 : (1 : R5).x2 = -1 := rfl
@[simp] theorem one_x3 : (1 : R5).x3 = -1 := rfl
@[simp] theorem one_x4 : (1 : R5).x4 = -1 := rfl
@[simp] theorem one_x5 : (1 : R5).x5 = -1 := rfl
@[simp] theorem add_x1 (x y : R5) : (x + y).x1 = x.x1 + y.x1 := rfl
@[simp] theorem add_x2 (x y : R5) : (x + y).x2 = x.x2 + y.x2 := rfl
@[simp] theorem add_x3 (x y : R5) : (x + y).x3 = x.x3 + y.x3 := rfl
@[simp] theorem add_x4 (x y : R5) : (x + y).x4 = x.x4 + y.x4 := rfl
@[simp] theorem add_x5 (x y : R5) : (x + y).x5 = x.x5 + y.x5 := rfl
@[simp] theorem neg_x1 (x : R5) : (-x).x1 = -x.x1 := rfl
@[simp] theorem neg_x2 (x : R5) : (-x).x2 = -x.x2 := rfl
@[simp] theorem neg_x3 (x : R5) : (-x).x3 = -x.x3 := rfl
@[simp] theorem neg_x4 (x : R5) : (-x).x4 = -x.x4 := rfl
@[simp] theorem neg_x5 (x : R5) : (-x).x5 = -x.x5 := rfl
@[simp] theorem sub_x1 (x y : R5) : (x - y).x1 = x.x1 - y.x1 := rfl
@[simp] theorem sub_x2 (x y : R5) : (x - y).x2 = x.x2 - y.x2 := rfl
@[simp] theorem sub_x3 (x y : R5) : (x - y).x3 = x.x3 - y.x3 := rfl
@[simp] theorem sub_x4 (x y : R5) : (x - y).x4 = x.x4 - y.x4 := rfl
@[simp] theorem sub_x5 (x y : R5) : (x - y).x5 = x.x5 - y.x5 := rfl
theorem mul_x1 (x y : R5) : (x * y).x1 =
    -2 * x.x1 * y.x1 + x.x1 * y.x2 + x.x2 * y.x1 - 2 * x.x2 * y.x2 + x.x2 * y.x3 + x.x3 * y.x2
     - 2 * x.x3 * y.x3 + x.x3 * y.x4 + x.x4 * y.x3 - 2 * x.x4 * y.x4 + x.x4 * y.x5 + x.x5 * y.x4
     - x.x5 * y.x5 := rfl
theorem mul_x2 (x y : R5) : (x * y).x2 =
    -x.x1 * y.x1 + x.x1 * y.x3 - 2 * x.x2 * y.x2 + x.x2 * y.x4 + x.x3 * y.x1 - 2 * x.x3 * y.x3
     + x.x3 * y.x5 + x.x4 * y.x2 - 2 * x.x4 * y.x4 + x.x4 * y.x5 + x.x5 * y.x3 + x.x5 * y.x4
     - 2 * x.x5 * y.x5 := rfl
theorem mul_x3 (x y : R5) : (x * y).x3 =
    -2 * x.x1 * y.x1 + x.x1 * y.x2 + x.x1 * y.x4 + x.x2 * y.x1 - 2 * x.x2 * y.x2 + x.x2 * y.x5
     - 2 * x.x3 * y.x3 + x.x3 * y.x5 + x.x4 * y.x1 - x.x4 * y.x4 + x.x5 * y.x2 + x.x5 * y.x3
     - 2 * x.x5 * y.x5 := rfl
theorem mul_x4 (x y : R5) : (x * y).x4 =
    -2 * x.x1 * y.x1 + x.x1 * y.x3 + x.x1 * y.x5 - x.x2 * y.x2 + x.x2 * y.x5 + x.x3 * y.x1
     - 2 * x.x3 * y.x3 + x.x3 * y.x4 + x.x4 * y.x3 - 2 * x.x4 * y.x4 + x.x5 * y.x1 + x.x5 * y.x2
     - 2 * x.x5 * y.x5 := rfl
theorem mul_x5 (x y : R5) : (x * y).x5 =
    -2 * x.x1 * y.x1 + x.x1 * y.x4 + x.x1 * y.x5 - 2 * x.x2 * y.x2 + x.x2 * y.x3 + x.x2 * y.x4
     + x.x3 * y.x2 - x.x3 * y.x3 + x.x4 * y.x1 + x.x4 * y.x2 - 2 * x.x4 * y.x4 + x.x5 * y.x1
     - 2 * x.x5 * y.x5 := rfl
@[simp] theorem natCast_x1 (n : ℕ) : (n : R5).x1 = -n := rfl
@[simp] theorem natCast_x2 (n : ℕ) : (n : R5).x2 = -n := rfl
@[simp] theorem natCast_x3 (n : ℕ) : (n : R5).x3 = -n := rfl
@[simp] theorem natCast_x4 (n : ℕ) : (n : R5).x4 = -n := rfl
@[simp] theorem natCast_x5 (n : ℕ) : (n : R5).x5 = -n := rfl
@[simp] theorem intCast_x1 (n : ℤ) : (n : R5).x1 = -n := rfl
@[simp] theorem intCast_x2 (n : ℤ) : (n : R5).x2 = -n := rfl
@[simp] theorem intCast_x3 (n : ℤ) : (n : R5).x3 = -n := rfl
@[simp] theorem intCast_x4 (n : ℤ) : (n : R5).x4 = -n := rfl
@[simp] theorem intCast_x5 (n : ℤ) : (n : R5).x5 = -n := rfl

/-- Reduce an identity between quintuples to five identities between integers. -/
macro "r5_ext" : tactic =>
  `(tactic| (ext <;>
    simp only [zero_x1, zero_x2, zero_x3, zero_x4, zero_x5, one_x1, one_x2, one_x3, one_x4,
      one_x5, add_x1, add_x2, add_x3, add_x4, add_x5, neg_x1, neg_x2, neg_x3, neg_x4, neg_x5,
      sub_x1, sub_x2, sub_x3, sub_x4, sub_x5, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5,
      natCast_x1, natCast_x2, natCast_x3, natCast_x4, natCast_x5, intCast_x1, intCast_x2,
      intCast_x3, intCast_x4, intCast_x5]))

instance : CommRing R5 where
  add_assoc x y z := by r5_ext <;> ring
  zero_add x := by r5_ext <;> ring
  add_zero x := by r5_ext <;> ring
  add_comm x y := by r5_ext <;> ring
  neg_add_cancel x := by r5_ext <;> ring
  sub_eq_add_neg x y := by r5_ext <;> ring
  left_distrib x y z := by r5_ext <;> ring
  right_distrib x y z := by r5_ext <;> ring
  zero_mul x := by r5_ext <;> ring
  mul_zero x := by r5_ext <;> ring
  mul_assoc x y z := by r5_ext <;> ring
  one_mul x := by r5_ext <;> ring
  mul_one x := by r5_ext <;> ring
  mul_comm x y := by r5_ext <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := rfl
  natCast_succ n := by r5_ext <;> push_cast <;> ring
  intCast_ofNat n := rfl
  intCast_negSucc n := by r5_ext <;> simp [Int.negSucc_eq]

@[simp] theorem ofNat_x1 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R5).x1 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x2 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R5).x2 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x3 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R5).x3 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x4 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R5).x4 = -OfNat.ofNat n := rfl
@[simp] theorem ofNat_x5 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R5).x5 = -OfNat.ofNat n := rfl

/-- Reduce an identity between quintuples to five identities between integers and prove them,
unfolding numerals and powers as well. -/
macro "r5" : tactic =>
  `(tactic| (ext <;>
    simp only [pow_succ, pow_zero, zero_x1, zero_x2, zero_x3, zero_x4, zero_x5, one_x1, one_x2,
      one_x3, one_x4, one_x5, add_x1, add_x2, add_x3, add_x4, add_x5, neg_x1, neg_x2, neg_x3,
      neg_x4, neg_x5, sub_x1, sub_x2, sub_x3, sub_x4, sub_x5, mul_x1, mul_x2, mul_x3, mul_x4,
      mul_x5, natCast_x1, natCast_x2, natCast_x3, natCast_x4, natCast_x5, intCast_x1, intCast_x2,
      intCast_x3, intCast_x4, intCast_x5, ofNat_x1, ofNat_x2, ofNat_x3, ofNat_x4, ofNat_x5] <;>
    ring))

/-! ### The basis `t₁, …, t₅` -/

/-- `t₁ = ζ + ζ⁻¹`. -/
def t1 : R5 := ⟨1, 0, 0, 0, 0⟩
/-- `t₂ = ζ² + ζ⁻²`. -/
def t2 : R5 := ⟨0, 1, 0, 0, 0⟩
/-- `t₃ = ζ³ + ζ⁻³`. -/
def t3 : R5 := ⟨0, 0, 1, 0, 0⟩
/-- `t₄ = ζ⁴ + ζ⁻⁴`. -/
def t4 : R5 := ⟨0, 0, 0, 1, 0⟩
/-- `t₅ = ζ⁵ + ζ⁻⁵`. -/
def t5 : R5 := ⟨0, 0, 0, 0, 1⟩

theorem t_sum : t1 + t2 + t3 + t4 + t5 = -1 := by decide

/-- Every number is `x₁t₁ + … + x₅t₅`. -/
theorem eq_components (x : R5) :
    x = (x.x1 : R5) * t1 + (x.x2 : R5) * t2 + (x.x3 : R5) * t3 + (x.x4 : R5) * t4
      + (x.x5 : R5) * t5 := by
  simp only [t1, t2, t3, t4, t5]; r5

/-! The product rule `t_i·t_j = t_(i+j) + t_(i−j)`, with `t₀ = 2` and `t_(11−k) = t_k`. -/

theorem t1_mul_t1 : t1 * t1 = t2 + 2 := by decide
theorem t1_mul_t2 : t1 * t2 = t1 + t3 := by decide
theorem t1_mul_t3 : t1 * t3 = t2 + t4 := by decide
theorem t1_mul_t4 : t1 * t4 = t3 + t5 := by decide
theorem t1_mul_t5 : t1 * t5 = t4 + t5 := by decide
theorem t2_mul_t2 : t2 * t2 = t4 + 2 := by decide
theorem t2_mul_t3 : t2 * t3 = t1 + t5 := by decide
theorem t2_mul_t4 : t2 * t4 = t2 + t5 := by decide
theorem t2_mul_t5 : t2 * t5 = t3 + t4 := by decide
theorem t3_mul_t3 : t3 * t3 = t5 + 2 := by decide
theorem t3_mul_t4 : t3 * t4 = t1 + t4 := by decide
theorem t3_mul_t5 : t3 * t5 = t2 + t3 := by decide
theorem t4_mul_t4 : t4 * t4 = t3 + 2 := by decide
theorem t4_mul_t5 : t4 * t5 = t1 + t2 := by decide
theorem t5_mul_t5 : t5 * t5 = t1 + 2 := by decide

/-! ### The substitution `ζ ↦ ζ²` -/

/-- The substitution `ζ ↦ ζ²`, that is `t_k ↦ t_(2k)`: `t₁ ↦ t₂ ↦ t₄ ↦ t₃ ↦ t₅ ↦ t₁`. Its iterates
`tau^[d]`, `d = 0..4`, are the five substitutions `ζ ↦ ζ^g` of the real numbers. -/
def tau : R5 →+* R5 where
  toFun x := ⟨x.x5, x.x1, x.x4, x.x2, x.x3⟩
  map_one' := by decide
  map_zero' := by decide
  map_add' x y := by r5_ext
  map_mul' x y := by r5_ext <;> ring

@[simp] theorem tau_x1 (x : R5) : (tau x).x1 = x.x5 := rfl
@[simp] theorem tau_x2 (x : R5) : (tau x).x2 = x.x1 := rfl
@[simp] theorem tau_x3 (x : R5) : (tau x).x3 = x.x4 := rfl
@[simp] theorem tau_x4 (x : R5) : (tau x).x4 = x.x2 := rfl
@[simp] theorem tau_x5 (x : R5) : (tau x).x5 = x.x3 := rfl

theorem tau_t1 : tau t1 = t2 := rfl
theorem tau_t2 : tau t2 = t4 := rfl
theorem tau_t3 : tau t3 = t5 := rfl
theorem tau_t4 : tau t4 = t3 := rfl
theorem tau_t5 : tau t5 = t1 := rfl

/-- Five applications of the substitution give the identity (`2⁵ = 32 ≡ −1` modulo 11, and
`t_(−k) = t_k`). -/
theorem tau_iterate_five (x : R5) : tau^[5] x = x := rfl

/-! ### The form `T` -/

/-- The sum of the components. (The sum of the five real values of `x` is `−csum x`.) -/
def csum (x : R5) : ℤ := x.x1 + x.x2 + x.x3 + x.x4 + x.x5

/-- `T x = 11·Σ x_k² − 2·(Σ x_k)²`. Read with real numbers: the sum of the squares of the five
real values of `x`. -/
def T (x : R5) : ℤ :=
  11 * (x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 + x.x4 ^ 2 + x.x5 ^ 2)
    - 2 * (x.x1 + x.x2 + x.x3 + x.x4 + x.x5) ^ 2

theorem T_zero : T 0 = 0 := by decide
theorem T_one : T 1 = 5 := by decide

theorem T_neg (x : R5) : T (-x) = T x := by
  simp only [T, neg_x1, neg_x2, neg_x3, neg_x4, neg_x5]; ring

/-- `T` does not change under the substitution. -/
theorem T_tau (x : R5) : T (tau x) = T x := by
  simp only [T, tau_x1, tau_x2, tau_x3, tau_x4, tau_x5]; ring

theorem T_tau_iterate (d : ℕ) (x : R5) : T (tau^[d] x) = T x := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', T_tau, ih]

/-- `T` as a sum of squares: `T x = 2·Σ_{i<j} (x_i − x_j)² + Σ x_k²`. -/
theorem T_eq (x : R5) :
    T x = 2 * ((x.x1 - x.x2) ^ 2 + (x.x1 - x.x3) ^ 2 + (x.x1 - x.x4) ^ 2 + (x.x1 - x.x5) ^ 2
        + (x.x2 - x.x3) ^ 2 + (x.x2 - x.x4) ^ 2 + (x.x2 - x.x5) ^ 2 + (x.x3 - x.x4) ^ 2
        + (x.x3 - x.x5) ^ 2 + (x.x4 - x.x5) ^ 2)
      + (x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 + x.x4 ^ 2 + x.x5 ^ 2) := by
  simp only [T]; ring

theorem T_nonneg (x : R5) : 0 ≤ T x := by
  rw [T_eq]; positivity

/-- The bound behind everything finite in this file: `9·T x = 33·a² + 3·Σ(3x_k − 2a)² +
18·Σ(x_i − x_j)²`, where `a` is one component and the sums run over the other four. -/
theorem form_bound (a b c d e : ℤ) :
    33 * a ^ 2 ≤
      9 * (11 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) - 2 * (a + b + c + d + e) ^ 2) := by
  linarith [sq_nonneg (3 * b - 2 * a), sq_nonneg (3 * c - 2 * a), sq_nonneg (3 * d - 2 * a),
    sq_nonneg (3 * e - 2 * a), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e),
    sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]

theorem sq_x1_le (x : R5) : 33 * x.x1 ^ 2 ≤ 9 * T x := form_bound x.x1 x.x2 x.x3 x.x4 x.x5
theorem sq_x2_le (x : R5) : 33 * x.x2 ^ 2 ≤ 9 * T x := by
  have := form_bound x.x2 x.x1 x.x3 x.x4 x.x5; simp only [T]; linarith
theorem sq_x3_le (x : R5) : 33 * x.x3 ^ 2 ≤ 9 * T x := by
  have := form_bound x.x3 x.x1 x.x2 x.x4 x.x5; simp only [T]; linarith
theorem sq_x4_le (x : R5) : 33 * x.x4 ^ 2 ≤ 9 * T x := by
  have := form_bound x.x4 x.x1 x.x2 x.x3 x.x5; simp only [T]; linarith
theorem sq_x5_le (x : R5) : 33 * x.x5 ^ 2 ≤ 9 * T x := by
  have := form_bound x.x5 x.x1 x.x2 x.x3 x.x4; simp only [T]; linarith

/-- `T x = 0` only for `x = 0`. -/
theorem T_eq_zero_iff (x : R5) : T x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 := sq_x1_le x
    have h2 := sq_x2_le x
    have h3 := sq_x3_le x
    have h4 := sq_x4_le x
    have h5 := sq_x5_le x
    rw [h] at h1 h2 h3 h4 h5
    ext
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm (by linarith) (sq_nonneg _))
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm (by linarith) (sq_nonneg _))
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm (by linarith) (sq_nonneg _))
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm (by linarith) (sq_nonneg _))
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm (by linarith) (sq_nonneg _))
  · rintro rfl; exact T_zero

theorem T_pos {x : R5} (hx : x ≠ 0) : 0 < T x :=
  lt_of_le_of_ne (T_nonneg x) fun h => hx ((T_eq_zero_iff x).mp h.symm)

private theorem abs_le_two_aux {a t : ℤ} (h : 33 * a ^ 2 ≤ 9 * t) (ht : t ≤ 22) :
    -2 ≤ a ∧ a ≤ 2 := by
  constructor <;> nlinarith

/-- `T x ≤ 22` puts every component of `x` in `[−2, 2]`. -/
theorem abs_le_two {x : R5} (h : T x ≤ 22) :
    (-2 ≤ x.x1 ∧ x.x1 ≤ 2) ∧ (-2 ≤ x.x2 ∧ x.x2 ≤ 2) ∧ (-2 ≤ x.x3 ∧ x.x3 ≤ 2) ∧
      (-2 ≤ x.x4 ∧ x.x4 ≤ 2) ∧ (-2 ≤ x.x5 ∧ x.x5 ≤ 2) :=
  ⟨abs_le_two_aux (sq_x1_le x) h, abs_le_two_aux (sq_x2_le x) h, abs_le_two_aux (sq_x3_le x) h,
    abs_le_two_aux (sq_x4_le x) h, abs_le_two_aux (sq_x5_le x) h⟩

/-! ### Numbers without an inverse -/

/-- The sum of the components of a product. Modulo 11 it says that `x ↦ 2·csum x` respects
products: it is `ζ ↦ 1`, the residue of `x` modulo the prime above 11. -/
theorem csum_mul (x y : R5) :
    csum (x * y) = 2 * csum x * csum y
      - 11 * (x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5) := by
  simp only [csum, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5]; ring

/-- A number whose component sum is divisible by 11 has no inverse. -/
theorem mul_ne_one_of_eleven_dvd {x : R5} (h : 11 ∣ csum x) (w : R5) : x * w ≠ 1 := by
  intro hw
  have h1 := csum_mul x w
  rw [hw] at h1
  obtain ⟨k, hk⟩ := h
  have h2 : (11 : ℤ) ∣ csum 1 :=
    ⟨2 * k * csum w - (x.x1 * w.x1 + x.x2 * w.x2 + x.x3 * w.x3 + x.x4 * w.x4 + x.x5 * w.x5),
      by rw [h1, hk]; ring⟩
  revert h2
  decide

/-- `2` has no inverse: the components of `2w` are even. -/
theorem two_mul_ne_one (w : R5) : 2 * w ≠ 1 := by
  intro h
  have := congrArg R5.x1 h
  rw [two_mul] at this
  simp only [add_x1, one_x1] at this
  omega

theorem neg_two_mul_ne_one (w : R5) : -2 * w ≠ 1 := by
  intro h
  have := congrArg R5.x1 h
  rw [neg_mul, two_mul] at this
  simp only [neg_x1, add_x1, one_x1] at this
  omega

theorem zero_mul_ne_one (w : R5) : 0 * w ≠ 1 := by
  rw [zero_mul]; decide

/-! ### The four known units -/

/-- `η₂ = t₁`, with inverse `t₁ + t₂ + t₅`. -/
def e2 : R5ˣ := ⟨⟨1, 0, 0, 0, 0⟩, ⟨1, 1, 0, 0, 1⟩, by decide, by decide⟩
/-- `η₃ = 1 + t₂`, with inverse `t₂ + t₃`. -/
def e3 : R5ˣ := ⟨⟨-1, 0, -1, -1, -1⟩, ⟨0, 1, 1, 0, 0⟩, by decide, by decide⟩
/-- `η₄ = t₁ + t₃`, with inverse `1 + t₃`. -/
def e4 : R5ˣ := ⟨⟨1, 0, 1, 0, 0⟩, ⟨-1, -1, 0, -1, -1⟩, by decide, by decide⟩
/-- `η₅ = 1 + t₂ + t₄`, with inverse `−t₅`. -/
def e5 : R5ˣ := ⟨⟨-1, 0, -1, 0, -1⟩, ⟨0, 0, 0, 0, -1⟩, by decide, by decide⟩

theorem e2_val : (e2 : R5) = t1 := rfl
theorem e3_val : (e3 : R5) = 1 + t2 := by decide
theorem e4_val : (e4 : R5) = t1 + t3 := by decide
theorem e5_val : (e5 : R5) = 1 + t2 + t4 := by decide
theorem e2_inv_val : ((e2⁻¹ : R5ˣ) : R5) = t1 + t2 + t5 := by decide
theorem e3_inv_val : ((e3⁻¹ : R5ˣ) : R5) = t2 + t3 := by decide
theorem e4_inv_val : ((e4⁻¹ : R5ˣ) : R5) = 1 + t3 := by decide
theorem e5_inv_val : ((e5⁻¹ : R5ˣ) : R5) = -t5 := by decide

/-- `u` is `± η₂^a η₃^b η₄^c η₅^d`. -/
def Known (u : R5ˣ) : Prop :=
  ∃ (s : R5ˣ) (a b c d : ℤ), (s = 1 ∨ s = -1) ∧ u = s * e2 ^ a * e3 ^ b * e4 ^ c * e5 ^ d

theorem Known.mul {u v : R5ˣ} (hu : Known u) (hv : Known v) : Known (u * v) := by
  obtain ⟨s, a, b, c, d, hs, rfl⟩ := hu
  obtain ⟨s', a', b', c', d', hs', rfl⟩ := hv
  refine ⟨s * s', a + a', b + b', c + c', d + d', ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp
  · simp only [zpow_add, mul_assoc, mul_left_comm]

theorem Known.inv {u : R5ˣ} (hu : Known u) : Known u⁻¹ := by
  obtain ⟨s, a, b, c, d, hs, rfl⟩ := hu
  refine ⟨s, -a, -b, -c, -d, hs, ?_⟩
  have hs' : s⁻¹ = s := by rcases hs with rfl | rfl <;> simp
  simp only [mul_inv, zpow_neg, hs']

/-- `(sign, a, b, c, d) ↦ ± η₂^a η₃^b η₄^c η₅^d` (`sign = true` is the minus sign). -/
def gen : Bool × ℤ × ℤ × ℤ × ℤ → R5ˣ
  | (s, a, b, c, d) => (if s then -1 else 1) * e2 ^ a * e3 ^ b * e4 ^ c * e5 ^ d

theorem known_gen (e : Bool × ℤ × ℤ × ℤ × ℤ) : Known (gen e) := by
  obtain ⟨s, a, b, c, d⟩ := e
  exact ⟨if s then -1 else 1, a, b, c, d, by cases s <;> simp, rfl⟩

/-- A table of quintuples, each with exponents: every entry `(x, e)` claims `x = gen e`. -/
def tableOK (tab : List (R5 × Bool × ℤ × ℤ × ℤ × ℤ)) : Bool :=
  tab.all fun p => decide (((gen p.2 : R5ˣ) : R5) = p.1)

theorem known_of_tableOK {tab : List (R5 × Bool × ℤ × ℤ × ℤ × ℤ)} (h : tableOK tab = true)
    {x : R5} (hx : x ∈ tab.map Prod.fst) : ∃ g : R5ˣ, Known g ∧ (g : R5) = x := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have := List.all_eq_true.mp h p hp
  exact ⟨gen p.2, known_gen _, of_decide_eq_true this⟩

/-! ### The identity -/

/-- `s₁ = t₂ = η₄/η₂`. -/
def s1 : R5 := ⟨0, 1, 0, 0, 0⟩
/-- `s₂ = −t₁ − t₅ = η₄η₅/(η₂η₃)`. -/
def s2 : R5 := ⟨-1, 0, 0, 0, -1⟩
/-- `s₃ = −t₂ − t₅ = η₃/η₂`. -/
def s3 : R5 := ⟨0, -1, 0, 0, -1⟩
/-- `s₄ = t₁ + t₂ + t₅ = 1/η₂`. -/
def s4 : R5 := ⟨1, 1, 0, 0, 1⟩
/-- `v₁ = η₃η₅`, the multiplier that goes with `s₁` and `s₂`. -/
def v1 : R5 := ⟨-3, 0, -3, -1, -2⟩
/-- `v₃ = η₅/η₂²`, the multiplier that goes with `s₃` and `s₄`. -/
def v3 : R5 := ⟨-2, -3, -1, 0, -3⟩

theorem s1_eq : s1 = ((e4 * e2⁻¹ : R5ˣ) : R5) := by decide
theorem s2_eq : s2 = ((e4 * e5 * (e2 * e3)⁻¹ : R5ˣ) : R5) := by decide
theorem s3_eq : s3 = ((e3 * e2⁻¹ : R5ˣ) : R5) := by decide
theorem s4_eq : s4 = ((e2⁻¹ : R5ˣ) : R5) := by decide
theorem v1_eq : v1 = ((e3 * e5 : R5ˣ) : R5) := by decide
theorem v3_eq : v3 = ((e5 * (e2 ^ 2)⁻¹ : R5ˣ) : R5) := by decide

/-- One block of the identity: `Σ_{j=0..4} [T(u·s^(j)) − T(u)] · T(v^(j)·y)`. -/
def orbitSum (u y s v : R5) : ℤ :=
  (T (u * s) - T u) * T (v * y)
    + (T (u * tau s) - T u) * T (tau v * y)
    + (T (u * tau^[2] s) - T u) * T (tau^[2] v * y)
    + (T (u * tau^[3] s) - T u) * T (tau^[3] v * y)
    + (T (u * tau^[4] s) - T u) * T (tau^[4] v * y)

/-- A block is `≥ 0` when none of the five units `s^(j)` lowers `T(u)`. -/
theorem orbitSum_nonneg {u s : R5} (y v : R5) (h0 : T u ≤ T (u * s))
    (h1 : T u ≤ T (u * tau s)) (h2 : T u ≤ T (u * tau^[2] s)) (h3 : T u ≤ T (u * tau^[3] s))
    (h4 : T u ≤ T (u * tau^[4] s)) : 0 ≤ orbitSum u y s v :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr h0) (T_nonneg _)) (mul_nonneg (sub_nonneg.mpr h1) (T_nonneg _)))
    (mul_nonneg (sub_nonneg.mpr h2) (T_nonneg _))) (mul_nonneg (sub_nonneg.mpr h3) (T_nonneg _)))
    (mul_nonneg (sub_nonneg.mpr h4) (T_nonneg _))

set_option maxHeartbeats 2000000 in
/-- **The identity.** For all quintuples `u`, `y`. An identity between integer polynomials of
degree 2 in the components of `u` and degree 2 in those of `y`. -/
theorem T_identity (u y : R5) :
    64000 * T (u * y) = 640 * T u * T y
      + 6 * orbitSum u y s1 v1 + 1 * orbitSum u y s2 v1
      + 23 * orbitSum u y s3 v3 + 42 * orbitSum u y s4 v3
      + 495 * T (u * y) + 152 * T (u * tau y) + 9 * T (u * tau^[2] y)
      + 31 * T (u * tau^[3] y) + 53 * T (u * tau^[4] y) := by
  simp only [orbitSum, T, s1, s2, s3, s4, v1, v3, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq, tau_x1, tau_x2, tau_x3, tau_x4, tau_x5, mul_x1, mul_x2, mul_x3,
    mul_x4, mul_x5]
  ring

/-! ### The twenty reducing units -/

/-- The twenty units `s_i^(j)`, `i = 1..4`, `j = 0..4`, each with its exponents
`(sign, a, b, c, d)`: the quintuple is `± η₂^a η₃^b η₄^c η₅^d`. -/
def redTable : List (R5 × Bool × ℤ × ℤ × ℤ × ℤ) := [
  (⟨0, 1, 0, 0, 0⟩, false, -1, 0, 1, 0),
  (⟨0, 0, 0, 1, 0⟩, true, 0, 1, -1, 0),
  (⟨0, 0, 1, 0, 0⟩, true, 0, -1, 0, 1),
  (⟨0, 0, 0, 0, 1⟩, true, 0, 0, 0, -1),
  (⟨1, 0, 0, 0, 0⟩, false, 1, 0, 0, 0),
  (⟨-1, 0, 0, 0, -1⟩, false, -1, -1, 1, 1),
  (⟨-1, -1, 0, 0, 0⟩, true, 0, 1, -1, -1),
  (⟨0, -1, 0, -1, 0⟩, false, 1, -1, 0, 1),
  (⟨0, 0, -1, -1, 0⟩, false, -1, 0, 1, -1),
  (⟨0, 0, -1, 0, -1⟩, false, 1, 1, -1, 0),
  (⟨0, -1, 0, 0, -1⟩, false, -1, 1, 0, 0),
  (⟨-1, 0, 0, -1, 0⟩, true, 0, 0, -1, 1),
  (⟨0, -1, -1, 0, 0⟩, true, 0, -1, 0, 0),
  (⟨0, 0, 0, -1, -1⟩, false, 1, 0, 0, -1),
  (⟨-1, 0, -1, 0, 0⟩, true, 0, 0, 1, 0),
  (⟨1, 1, 0, 0, 1⟩, false, -1, 0, 0, 0),
  (⟨1, 1, 0, 1, 0⟩, false, 1, 0, -1, 0),
  (⟨0, 1, 1, 1, 0⟩, true, 0, -1, 1, 0),
  (⟨0, 0, 1, 1, 1⟩, true, 0, 1, 0, -1),
  (⟨1, 0, 1, 0, 1⟩, true, 0, 0, 0, 1)]

/-- The twenty units `s_i^(j)` as quintuples. -/
def redUnits : List R5 := redTable.map Prod.fst

theorem redTable_ok : tableOK redTable = true := by decide +kernel

/-- Each of the twenty is a known unit. -/
theorem redUnits_known {s : R5} (hs : s ∈ redUnits) : ∃ g : R5ˣ, Known g ∧ (g : R5) = s :=
  known_of_tableOK redTable_ok hs

/-- `u` is reduced: none of the twenty units lowers `T(u)`. -/
def Reduced (u : R5) : Prop := ∀ s ∈ redUnits, T u ≤ T (u * s)

/-- **The bound.** If `u·w = 1` and `u` is reduced, then `T(u)·T(w) ≤ 496`. -/
theorem T_mul_T_le {u w : R5} (huw : u * w = 1) (h : Reduced u) : T u * T w ≤ 496 := by
  have key := T_identity u w
  rw [huw, T_one] at key
  have o1 : 0 ≤ orbitSum u w s1 v1 :=
    orbitSum_nonneg w v1 (h _ (by decide)) (h _ (by decide)) (h _ (by decide)) (h _ (by decide))
      (h _ (by decide))
  have o2 : 0 ≤ orbitSum u w s2 v1 :=
    orbitSum_nonneg w v1 (h _ (by decide)) (h _ (by decide)) (h _ (by decide)) (h _ (by decide))
      (h _ (by decide))
  have o3 : 0 ≤ orbitSum u w s3 v3 :=
    orbitSum_nonneg w v3 (h _ (by decide)) (h _ (by decide)) (h _ (by decide)) (h _ (by decide))
      (h _ (by decide))
  have o4 : 0 ≤ orbitSum u w s4 v3 :=
    orbitSum_nonneg w v3 (h _ (by decide)) (h _ (by decide)) (h _ (by decide)) (h _ (by decide))
      (h _ (by decide))
  linarith [T_nonneg (u * tau w), T_nonneg (u * tau^[2] w), T_nonneg (u * tau^[3] w),
    T_nonneg (u * tau^[4] w)]

/-- A reduced unit, or its inverse, has `T ≤ 22` (`23² = 529 > 496`). -/
theorem T_le_or_T_le {u w : R5} (huw : u * w = 1) (h : Reduced u) : T u ≤ 22 ∨ T w ≤ 22 := by
  by_contra hc
  have hc' := not_or.mp hc
  have h1 := T_mul_T_le huw h
  have h2 : 23 * 23 ≤ T u * T w := mul_le_mul (by omega) (by omega) (by norm_num) (T_nonneg u)
  omega

/-! ### The finite list -/

/-- The 72 quintuples with `0 < T ≤ 16`, each with its exponents `(sign, a, b, c, d)`: the
quintuple is `± η₂^a η₃^b η₄^c η₅^d`. In order of `T`: 2 with `T = 5` (`±1`), 10 with `T = 9`,
10 with `T = 12`, 20 with `T = 14`, 20 with `T = 15`, 10 with `T = 16`. -/
def smallTable : List (R5 × Bool × ℤ × ℤ × ℤ × ℤ) := [
  (⟨-1, -1, -1, -1, -1⟩, false, 0, 0, 0, 0), (⟨1, 1, 1, 1, 1⟩, true, 0, 0, 0, 0),
  (⟨-1, 0, 0, 0, 0⟩, true, 1, 0, 0, 0), (⟨0, -1, 0, 0, 0⟩, true, -1, 0, 1, 0),
  (⟨0, 0, -1, 0, 0⟩, false, 0, -1, 0, 1), (⟨0, 0, 0, -1, 0⟩, false, 0, 1, -1, 0),
  (⟨0, 0, 0, 0, -1⟩, false, 0, 0, 0, -1), (⟨0, 0, 0, 0, 1⟩, true, 0, 0, 0, -1),
  (⟨0, 0, 0, 1, 0⟩, true, 0, 1, -1, 0), (⟨0, 0, 1, 0, 0⟩, true, 0, -1, 0, 1),
  (⟨0, 1, 0, 0, 0⟩, false, -1, 0, 1, 0), (⟨1, 0, 0, 0, 0⟩, false, 1, 0, 0, 0),
  (⟨-1, -1, -1, -1, 0⟩, true, 1, -1, 0, 0), (⟨-1, -1, -1, 0, -1⟩, true, -1, 0, 0, 1),
  (⟨-1, -1, 0, -1, -1⟩, false, 0, 0, -1, 0), (⟨-1, 0, -1, -1, -1⟩, false, 0, 1, 0, 0),
  (⟨0, -1, -1, -1, -1⟩, false, 0, 0, 1, -1), (⟨0, 1, 1, 1, 1⟩, true, 0, 0, 1, -1),
  (⟨1, 0, 1, 1, 1⟩, true, 0, 1, 0, 0), (⟨1, 1, 0, 1, 1⟩, true, 0, 0, -1, 0),
  (⟨1, 1, 1, 0, 1⟩, false, -1, 0, 0, 1), (⟨1, 1, 1, 1, 0⟩, false, 1, -1, 0, 0),
  (⟨-1, -1, 0, 0, 0⟩, true, 0, 1, -1, -1), (⟨-1, 0, -1, 0, 0⟩, true, 0, 0, 1, 0),
  (⟨-1, 0, 0, -1, 0⟩, true, 0, 0, -1, 1), (⟨-1, 0, 0, 0, -1⟩, false, -1, -1, 1, 1),
  (⟨0, -1, -1, 0, 0⟩, true, 0, -1, 0, 0), (⟨0, -1, 0, -1, 0⟩, false, 1, -1, 0, 1),
  (⟨0, -1, 0, 0, -1⟩, false, -1, 1, 0, 0), (⟨0, 0, -1, -1, 0⟩, false, -1, 0, 1, -1),
  (⟨0, 0, -1, 0, -1⟩, false, 1, 1, -1, 0), (⟨0, 0, 0, -1, -1⟩, false, 1, 0, 0, -1),
  (⟨0, 0, 0, 1, 1⟩, true, 1, 0, 0, -1), (⟨0, 0, 1, 0, 1⟩, true, 1, 1, -1, 0),
  (⟨0, 0, 1, 1, 0⟩, true, -1, 0, 1, -1), (⟨0, 1, 0, 0, 1⟩, true, -1, 1, 0, 0),
  (⟨0, 1, 0, 1, 0⟩, true, 1, -1, 0, 1), (⟨0, 1, 1, 0, 0⟩, false, 0, -1, 0, 0),
  (⟨1, 0, 0, 0, 1⟩, true, -1, -1, 1, 1), (⟨1, 0, 0, 1, 0⟩, false, 0, 0, -1, 1),
  (⟨1, 0, 1, 0, 0⟩, false, 0, 0, 1, 0), (⟨1, 1, 0, 0, 0⟩, false, 0, 1, -1, -1),
  (⟨-1, -1, -1, 0, 0⟩, true, -1, 0, 2, -1), (⟨-1, -1, 0, -1, 0⟩, true, 1, 0, -1, 0),
  (⟨-1, -1, 0, 0, -1⟩, true, -1, 0, 0, 0), (⟨-1, 0, -1, -1, 0⟩, true, -1, -1, 0, 2),
  (⟨-1, 0, -1, 0, -1⟩, false, 0, 0, 0, 1), (⟨-1, 0, 0, -1, -1⟩, false, 2, -1, 0, 0),
  (⟨0, -1, -1, -1, 0⟩, false, 0, -1, 1, 0), (⟨0, -1, -1, 0, -1⟩, false, 0, 0, -1, -1),
  (⟨0, -1, 0, -1, -1⟩, false, 0, 2, -1, 0), (⟨0, 0, -1, -1, -1⟩, false, 0, 1, 0, -1),
  (⟨0, 0, 1, 1, 1⟩, true, 0, 1, 0, -1), (⟨0, 1, 0, 1, 1⟩, true, 0, 2, -1, 0),
  (⟨0, 1, 1, 0, 1⟩, true, 0, 0, -1, -1), (⟨0, 1, 1, 1, 0⟩, true, 0, -1, 1, 0),
  (⟨1, 0, 0, 1, 1⟩, true, 2, -1, 0, 0), (⟨1, 0, 1, 0, 1⟩, true, 0, 0, 0, 1),
  (⟨1, 0, 1, 1, 0⟩, false, -1, -1, 0, 2), (⟨1, 1, 0, 0, 1⟩, false, -1, 0, 0, 0),
  (⟨1, 1, 0, 1, 0⟩, false, 1, 0, -1, 0), (⟨1, 1, 1, 0, 0⟩, false, -1, 0, 2, -1),
  (⟨-2, -1, -1, -1, -1⟩, true, 0, 1, -1, 1), (⟨-1, -2, -1, -1, -1⟩, false, -1, -1, 0, 1),
  (⟨-1, -1, -2, -1, -1⟩, false, 1, -1, 1, 0), (⟨-1, -1, -1, -2, -1⟩, false, 1, 0, -1, -1),
  (⟨-1, -1, -1, -1, -2⟩, false, -1, 1, 1, -1), (⟨1, 1, 1, 1, 2⟩, true, -1, 1, 1, -1),
  (⟨1, 1, 1, 2, 1⟩, true, 1, 0, -1, -1), (⟨1, 1, 2, 1, 1⟩, true, 1, -1, 1, 0),
  (⟨1, 2, 1, 1, 1⟩, true, -1, -1, 0, 1), (⟨2, 1, 1, 1, 1⟩, false, 0, 1, -1, 1)]

/-- The 72 quintuples of the table. -/
def smallUnits : List R5 := smallTable.map Prod.fst

theorem smallTable_ok : tableOK smallTable = true := by decide +kernel

/-- What is true of every quintuple with `T ≤ 22`, as a computable test: it is `0`, or `T ≥ 5`
and it is `±2`, or has component sum 0, or is in the table. -/
def smallCheck (x : R5) : Bool :=
  decide (22 < T x) || (decide (x = 0) ||
    (decide (5 ≤ T x) &&
      (decide (x = 2) || (decide (x = -2) || (decide (csum x = 0) || decide (x ∈ smallUnits))))))

/-- The test holds on the whole box `[−2, 2]⁵` (3125 quintuples, 95 of them with `T ≤ 22`). -/
theorem smallCheck_box :
    ((List.range 5).all fun i1 => (List.range 5).all fun i2 => (List.range 5).all fun i3 =>
      (List.range 5).all fun i4 => (List.range 5).all fun i5 =>
        smallCheck ⟨(i1 : ℤ) - 2, (i2 : ℤ) - 2, (i3 : ℤ) - 2, (i4 : ℤ) - 2, (i5 : ℤ) - 2⟩)
      = true := by
  decide +kernel

theorem smallCheck_of_T_le {x : R5} (h : T x ≤ 22) : smallCheck x = true := by
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩⟩ := abs_le_two h
  have key := smallCheck_box
  simp only [List.all_eq_true, List.mem_range] at key
  have := key (x.x1 + 2).toNat (by omega) (x.x2 + 2).toNat (by omega) (x.x3 + 2).toNat (by omega)
    (x.x4 + 2).toNat (by omega) (x.x5 + 2).toNat (by omega)
  have e1 : ((x.x1 + 2).toNat : ℤ) - 2 = x.x1 := by omega
  have e2 : ((x.x2 + 2).toNat : ℤ) - 2 = x.x2 := by omega
  have e3 : ((x.x3 + 2).toNat : ℤ) - 2 = x.x3 := by omega
  have e4 : ((x.x4 + 2).toNat : ℤ) - 2 = x.x4 := by omega
  have e5 : ((x.x5 + 2).toNat : ℤ) - 2 = x.x5 := by omega
  rw [e1, e2, e3, e4, e5] at this
  exact this

/-- **The finite list.** A quintuple with `T ≤ 22` is `0`, or has `T ≥ 5` and is `2`, `−2`, one of
the 20 with component sum 0, or one of the 72 known units of the table. -/
theorem small_cases {x : R5} (h : T x ≤ 22) :
    x = 0 ∨ (5 ≤ T x ∧ (x = 2 ∨ x = -2 ∨ csum x = 0 ∨ ∃ g : R5ˣ, Known g ∧ (g : R5) = x)) := by
  have hc := smallCheck_of_T_le h
  simp only [smallCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with hc | hc | ⟨h5, hc⟩
  · omega
  · exact Or.inl hc
  · refine Or.inr ⟨h5, ?_⟩
    rcases hc with hc | hc | hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr (known_of_tableOK smallTable_ok hc)))

/-- `T x ≥ 5` for `x ≠ 0`. -/
theorem five_le_T {x : R5} (hx : x ≠ 0) : 5 ≤ T x := by
  by_cases h : T x ≤ 22
  · rcases small_cases h with h0 | ⟨h5, -⟩
    · exact absurd h0 hx
    · exact h5
  · omega

/-- A unit with `T ≤ 22` is a known unit. -/
theorem known_of_T_le_22 (u : R5ˣ) (h : T (u : R5) ≤ 22) : Known u := by
  rcases small_cases h with h0 | ⟨-, h2 | h2 | h2 | ⟨g, hg, hgu⟩⟩
  · exact absurd u.mul_inv (by rw [h0]; exact zero_mul_ne_one _)
  · exact absurd u.mul_inv (by rw [h2]; exact two_mul_ne_one _)
  · exact absurd u.mul_inv (by rw [h2]; exact neg_two_mul_ne_one _)
  · exact absurd u.mul_inv (mul_ne_one_of_eleven_dvd (by rw [h2]; exact dvd_zero _) _)
  · rwa [← Units.ext hgu]

/-! ### The descent -/

/-- Induction on `T(u)`: a unit that is not reduced is made smaller by one of the twenty known
units; a reduced one, or its inverse, is on the finite list. -/
theorem known_of_T_le (n : ℕ) : ∀ u : R5ˣ, T (u : R5) ≤ n → Known u := by
  induction n with
  | zero =>
    intro u hu
    exact known_of_T_le_22 u (by push_cast at hu; omega)
  | succ n ih =>
    intro u hu
    by_cases hred : Reduced (u : R5)
    · rcases T_le_or_T_le u.mul_inv hred with h | h
      · exact known_of_T_le_22 u h
      · simpa using (known_of_T_le_22 u⁻¹ h).inv
    · simp only [Reduced, not_forall, not_le] at hred
      obtain ⟨s, hs, hlt⟩ := hred
      obtain ⟨g, hg, rfl⟩ := redUnits_known hs
      have h1 : Known (u * g) := ih (u * g) (by rw [Units.val_mul]; push_cast at hu; omega)
      simpa using h1.mul hg.inv

/-- **Every unit of the real numbers built from an 11th root of unity is
`± η₂^a · η₃^b · η₄^c · η₅^d`.** -/
theorem real_unit_eq (u : R5ˣ) :
    ∃ (s : R5ˣ) (a b c d : ℤ), (s = 1 ∨ s = -1) ∧
      u = s * R5.e2 ^ a * R5.e3 ^ b * R5.e4 ^ c * R5.e5 ^ d :=
  known_of_T_le (T (u : R5)).toNat u (by have := T_nonneg (u : R5); omega)

end R5

end Fermat.Zeta11

#print axioms Fermat.Zeta11.R5.real_unit_eq
