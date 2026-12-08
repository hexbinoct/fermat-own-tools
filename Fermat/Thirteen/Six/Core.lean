/-!
# Numbers with six whole-number components: the type and its operations

The first part of `Fermat/Thirteen/Six/Basic.lean`, kept in a file of its own that imports
nothing. The certificate files for division with remainder (`Cells*.lean`) need only this, and
checking them without Mathlib loaded takes a fraction of the memory.

A number is six integers `(x0, …, x5)`, read as `x0·t₁ + x1·t₂ + x2·t₄ + x3·t₅ + x4·t₃ + x5·t₆`
with `t_k = ζ^k + ζ^(−k)`, `ζ` a 13th root of unity that is never mentioned. See `Basic.lean`
for where the rule of multiplication comes from and for everything that is proved about it.
-/

namespace Fermat.Thirteen.Six

/-- A number `x0·t₁ + x1·t₂ + x2·t₄ + x3·t₅ + x4·t₃ + x5·t₆`: six integers. -/
@[ext]
structure R6 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
deriving DecidableEq

instance : Zero R6 := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
/-- One is `−t₁ − t₂ − t₃ − t₄ − t₅ − t₆`. -/
instance : One R6 := ⟨⟨-1, -1, -1, -1, -1, -1⟩⟩
instance : Add R6 :=
  ⟨fun x y => ⟨x.x0 + y.x0, x.x1 + y.x1, x.x2 + y.x2, x.x3 + y.x3, x.x4 + y.x4, x.x5 + y.x5⟩⟩
instance : Neg R6 := ⟨fun x => ⟨-x.x0, -x.x1, -x.x2, -x.x3, -x.x4, -x.x5⟩⟩
instance : Sub R6 :=
  ⟨fun x y => ⟨x.x0 - y.x0, x.x1 - y.x1, x.x2 - y.x2, x.x3 - y.x3, x.x4 - y.x4, x.x5 - y.x5⟩⟩

/-- The product, from the table of the products `t_i t_j` (see the head of the file). -/
instance : Mul R6 := ⟨fun x y =>
  ⟨-2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) -
      2 * (x.x4 * y.x4) - x.x5 * y.x5 + (x.x0 * y.x1 + x.x1 * y.x0) + (x.x1 * y.x4 + x.x4 * y.x1) +
      (x.x2 * y.x3 + x.x3 * y.x2) + (x.x2 * y.x4 + x.x4 * y.x2) + (x.x3 * y.x5 + x.x5 * y.x3),
   -(x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) - 2 * (x.x4 * y.x4) -
      2 * (x.x5 * y.x5) + (x.x0 * y.x4 + x.x4 * y.x0) + (x.x1 * y.x2 + x.x2 * y.x1) +
      (x.x2 * y.x5 + x.x5 * y.x2) + (x.x3 * y.x4 + x.x4 * y.x3) + (x.x3 * y.x5 + x.x5 * y.x3),
   -2 * (x.x0 * y.x0) - x.x1 * y.x1 - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) - 2 * (x.x4 * y.x4) -
      2 * (x.x5 * y.x5) + (x.x0 * y.x3 + x.x3 * y.x0) + (x.x0 * y.x4 + x.x4 * y.x0) +
      (x.x1 * y.x5 + x.x5 * y.x1) + (x.x2 * y.x3 + x.x3 * y.x2) + (x.x4 * y.x5 + x.x5 * y.x4),
   -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - x.x2 * y.x2 - 2 * (x.x3 * y.x3) - 2 * (x.x4 * y.x4) -
      2 * (x.x5 * y.x5) + (x.x0 * y.x2 + x.x2 * y.x0) + (x.x0 * y.x5 + x.x5 * y.x0) +
      (x.x1 * y.x4 + x.x4 * y.x1) + (x.x1 * y.x5 + x.x5 * y.x1) + (x.x3 * y.x4 + x.x4 * y.x3),
   -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - x.x3 * y.x3 - 2 * (x.x4 * y.x4) -
      2 * (x.x5 * y.x5) + (x.x0 * y.x1 + x.x1 * y.x0) + (x.x0 * y.x2 + x.x2 * y.x0) +
      (x.x1 * y.x3 + x.x3 * y.x1) + (x.x2 * y.x5 + x.x5 * y.x2) + (x.x4 * y.x5 + x.x5 * y.x4),
   -2 * (x.x0 * y.x0) - 2 * (x.x1 * y.x1) - 2 * (x.x2 * y.x2) - 2 * (x.x3 * y.x3) - x.x4 * y.x4 -
      2 * (x.x5 * y.x5) + (x.x0 * y.x3 + x.x3 * y.x0) + (x.x0 * y.x5 + x.x5 * y.x0) +
      (x.x1 * y.x2 + x.x2 * y.x1) + (x.x1 * y.x3 + x.x3 * y.x1) + (x.x2 * y.x4 + x.x4 * y.x2)⟩⟩

/-- The whole number `n` is the sextuple `(−n, …, −n)`. -/
instance : NatCast R6 :=
  ⟨fun n => ⟨-(n : Int), -(n : Int), -(n : Int), -(n : Int), -(n : Int), -(n : Int)⟩⟩
/-- The whole number `n` is the sextuple `(−n, …, −n)`. -/
instance : IntCast R6 := ⟨fun n => ⟨-n, -n, -n, -n, -n, -n⟩⟩

/-- `t₁ = ζ + ζ⁻¹`. -/
def e0 : R6 := ⟨1, 0, 0, 0, 0, 0⟩
/-- `t₂ = ζ² + ζ⁻²`. -/
def e1 : R6 := ⟨0, 1, 0, 0, 0, 0⟩
/-- `t₄ = ζ⁴ + ζ⁻⁴`. -/
def e2 : R6 := ⟨0, 0, 1, 0, 0, 0⟩
/-- `t₅ = ζ⁵ + ζ⁻⁵` (it is `t₈`). -/
def e3 : R6 := ⟨0, 0, 0, 1, 0, 0⟩
/-- `t₃ = ζ³ + ζ⁻³` (it is `t₁₆`). -/
def e4 : R6 := ⟨0, 0, 0, 0, 1, 0⟩
/-- `t₆ = ζ⁶ + ζ⁻⁶`. -/
def e5 : R6 := ⟨0, 0, 0, 0, 0, 1⟩


end Fermat.Thirteen.Six
