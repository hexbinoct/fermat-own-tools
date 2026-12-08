import Fermat.Thirteen.Six.Core

/-!
# The check behind division with remainder for the six-component numbers

Division with remainder for `R6` (`Fermat/Thirteen/Six/Euclid.lean`) rests on a finite
certificate: the cube of remainders is cut into cells, and each cell comes with a unit `u` and
a way to find a whole point `q` such that the trace form of `u·t − q` is below 6 for every
point `t` of the cell. This file defines the certificate and the function that checks it.
Nothing is proved here; the functions are written so that the kernel can evaluate them
(products instead of powers, no proofs inside), and the file imports only
`Fermat/Thirteen/Six/Core.lean`: no Mathlib, so that the certificate files are cheap to check.

A cell of side `1/den` is given by the odd numbers `n_i = 2j_i + 1`: its centre is
`(n_i / (2·den))`. With `den2 = 2·den`, `v = u·n` (the image of the centre, scaled),
`q = round(v / den2) + δ` with `δ ∈ {−1, 0, 1}⁶` read off the code, and `W = v − den2·q`:

    T(W) + 2·Σ_k |B(W, u·e_k)| + K_u < 6·den2²        (`boundOK`)

where `B` is the bilinear form of `T` and `K_u` bounds `T(±u·e_0 ± … ± u·e_5)`.

The certificate lists only the cells with `j_0 ≥ j_1, …, j_5` and `Σ j_i ≤ 24` (side 1/8); the
conjugation and `x ↦ −x` carry every other cell to one of these. A cell is a `leaf` (one
code), or `split` into its 64 halves (64 codes), or `skip` (allowed only if `Σ j_i > 24`).
The data are produced by `experiments/path_w_cells.c` and `tools/gen_six_division.py`.
-/

namespace Fermat.Thirteen.Six

/-- The trace form, written with products. -/
def Tq (w : R6) : Int :=
  13 * (w.x0 * w.x0 + w.x1 * w.x1 + w.x2 * w.x2 + w.x3 * w.x3 + w.x4 * w.x4 + w.x5 * w.x5)
    - 2 * ((w.x0 + w.x1 + w.x2 + w.x3 + w.x4 + w.x5) * (w.x0 + w.x1 + w.x2 + w.x3 + w.x4 + w.x5))

/-- The bilinear form of the trace form: `T(x + y) = T x + 2·B x y + T y`. -/
def Bf (x y : R6) : Int :=
  13 * (x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5)
    - 2 * ((x.x0 + x.x1 + x.x2 + x.x3 + x.x4 + x.x5) * (y.x0 + y.x1 + y.x2 + y.x3 + y.x4 + y.x5))

/-- A unit with its inverse, its products with the six basis elements, and a bound `K`. -/
structure UnitData where
  u : R6
  uinv : R6
  c0 : R6
  c1 : R6
  c2 : R6
  c3 : R6
  c4 : R6
  c5 : R6
  K : Int

/-- `n0·c0 + … + n5·c5`, by components. -/
def lin (d : UnitData) (n0 n1 n2 n3 n4 n5 : Int) : R6 :=
  ⟨n0 * d.c0.x0 + n1 * d.c1.x0 + n2 * d.c2.x0 + n3 * d.c3.x0 + n4 * d.c4.x0 + n5 * d.c5.x0,
   n0 * d.c0.x1 + n1 * d.c1.x1 + n2 * d.c2.x1 + n3 * d.c3.x1 + n4 * d.c4.x1 + n5 * d.c5.x1,
   n0 * d.c0.x2 + n1 * d.c1.x2 + n2 * d.c2.x2 + n3 * d.c3.x2 + n4 * d.c4.x2 + n5 * d.c5.x2,
   n0 * d.c0.x3 + n1 * d.c1.x3 + n2 * d.c2.x3 + n3 * d.c3.x3 + n4 * d.c4.x3 + n5 * d.c5.x3,
   n0 * d.c0.x4 + n1 * d.c1.x4 + n2 * d.c2.x4 + n3 * d.c3.x4 + n4 * d.c4.x4 + n5 * d.c5.x4,
   n0 * d.c0.x5 + n1 * d.c1.x5 + n2 * d.c2.x5 + n3 * d.c3.x5 + n4 * d.c4.x5 + n5 * d.c5.x5⟩

/-- Rounding of `x / den2`, moved by the digit `k % 3` minus one. -/
def rnd (x den2 : Int) (k : Nat) : Int := (x + den2 / 2) / den2 + (((k % 3 : Nat) : Int) - 1)

/-- The whole point `q` attached to a cell and a code. -/
def quo6 (d : UnitData) (den2 n0 n1 n2 n3 n4 n5 : Int) (k : Nat) : R6 :=
  ⟨rnd (lin d n0 n1 n2 n3 n4 n5).x0 den2 k, rnd (lin d n0 n1 n2 n3 n4 n5).x1 den2 (k / 3),
   rnd (lin d n0 n1 n2 n3 n4 n5).x2 den2 (k / 9), rnd (lin d n0 n1 n2 n3 n4 n5).x3 den2 (k / 27),
   rnd (lin d n0 n1 n2 n3 n4 n5).x4 den2 (k / 81), rnd (lin d n0 n1 n2 n3 n4 n5).x5 den2 (k / 243)⟩

/-- `W = v − den2·q`. -/
def rem6 (d : UnitData) (den2 n0 n1 n2 n3 n4 n5 : Int) (k : Nat) : R6 :=
  ⟨(lin d n0 n1 n2 n3 n4 n5).x0 - den2 * (quo6 d den2 n0 n1 n2 n3 n4 n5 k).x0,
   (lin d n0 n1 n2 n3 n4 n5).x1 - den2 * (quo6 d den2 n0 n1 n2 n3 n4 n5 k).x1,
   (lin d n0 n1 n2 n3 n4 n5).x2 - den2 * (quo6 d den2 n0 n1 n2 n3 n4 n5 k).x2,
   (lin d n0 n1 n2 n3 n4 n5).x3 - den2 * (quo6 d den2 n0 n1 n2 n3 n4 n5 k).x3,
   (lin d n0 n1 n2 n3 n4 n5).x4 - den2 * (quo6 d den2 n0 n1 n2 n3 n4 n5 k).x4,
   (lin d n0 n1 n2 n3 n4 n5).x5 - den2 * (quo6 d den2 n0 n1 n2 n3 n4 n5 k).x5⟩

/-- The inequality that settles a cell. -/
def boundOK (d : UnitData) (den2 : Int) (W : R6) : Bool :=
  decide (Tq W + 2 * (((Bf W d.c0).natAbs : Int) + (Bf W d.c1).natAbs + (Bf W d.c2).natAbs
    + (Bf W d.c3).natAbs + (Bf W d.c4).natAbs + (Bf W d.c5).natAbs) + d.K < 6 * (den2 * den2))

/-- A cell with centre `n / den2` is settled by the code: unit number `code % 128`, digits of
`code / 128` for the whole point. -/
def cellOK (tab : List UnitData) (den2 n0 n1 n2 n3 n4 n5 : Int) (code : Nat) : Bool :=
  match tab[code % 128]? with
  | none => false
  | some d => boundOK d den2 (rem6 d den2 n0 n1 n2 n3 n4 n5 (code / 128))

/-- What is checked once for each unit of the table: `u·u⁻¹ = 1`, the six products, and the
bound `K` at the 64 corners. -/
def unitOK (d : UnitData) : Bool :=
  decide (d.u * d.uinv = 1) && decide (d.c0 = d.u * e0) && decide (d.c1 = d.u * e1)
    && decide (d.c2 = d.u * e2) && decide (d.c3 = d.u * e3) && decide (d.c4 = d.u * e4)
    && decide (d.c5 = d.u * e5)
    && (List.range 64).all fun s =>
      decide (Tq (lin d (2 * ((s % 2 : Nat) : Int) - 1) (2 * ((s / 2 % 2 : Nat) : Int) - 1)
        (2 * ((s / 4 % 2 : Nat) : Int) - 1) (2 * ((s / 8 % 2 : Nat) : Int) - 1)
        (2 * ((s / 16 % 2 : Nat) : Int) - 1) (2 * ((s / 32 % 2 : Nat) : Int) - 1)) ≤ d.K)

/-- A cell of the certificate. -/
inductive Cell where
  | leaf (code : Nat)
  | split (codes : List Nat)
  | skip

/-- The 64 halves of the cell with centre `n / 16`: the half number `s` has centre
`(2n − 1 + 2·bit_i(s)) / 32`. -/
def subOK (tab : List UnitData) (n0 n1 n2 n3 n4 n5 : Int) : Nat → List Nat → Bool
  | s, [] => s == 64
  | s, c :: l =>
    cellOK tab 32 (2 * n0 - 1 + 2 * ((s % 2 : Nat) : Int)) (2 * n1 - 1 + 2 * ((s / 2 % 2 : Nat) : Int))
      (2 * n2 - 1 + 2 * ((s / 4 % 2 : Nat) : Int)) (2 * n3 - 1 + 2 * ((s / 8 % 2 : Nat) : Int))
      (2 * n4 - 1 + 2 * ((s / 16 % 2 : Nat) : Int)) (2 * n5 - 1 + 2 * ((s / 32 % 2 : Nat) : Int)) c
      && subOK tab n0 n1 n2 n3 n4 n5 (s + 1) l

/-- One cell of side 1/8 with centre `n / 16`. -/
def cOK (tab : List UnitData) (n0 n1 n2 n3 n4 n5 : Int) : Cell → Bool
  | .leaf code => cellOK tab 16 n0 n1 n2 n3 n4 n5 code
  | .split codes => subOK tab n0 n1 n2 n3 n4 n5 0 codes
  | .skip => decide (54 < n0 + n1 + n2 + n3 + n4 + n5)

/-- A row of cells: the last index runs over `1, 3, …, lim − 2`. -/
def chk5 (tab : List UnitData) (lim n0 n1 n2 n3 n4 : Int) : Int → List Cell → Bool
  | n, [] => n == lim
  | n, c :: l => cOK tab n0 n1 n2 n3 n4 n c && chk5 tab lim n0 n1 n2 n3 n4 (n + 2) l

def chk4 (tab : List UnitData) (lim n0 n1 n2 n3 : Int) : Int → List (List Cell) → Bool
  | n, [] => n == lim
  | n, c :: l => chk5 tab lim n0 n1 n2 n3 n 1 c && chk4 tab lim n0 n1 n2 n3 (n + 2) l

def chk3 (tab : List UnitData) (lim n0 n1 n2 : Int) : Int → List (List (List Cell)) → Bool
  | n, [] => n == lim
  | n, c :: l => chk4 tab lim n0 n1 n2 n 1 c && chk3 tab lim n0 n1 n2 (n + 2) l

/-- The block of cells with given `j_0`, `j_1` (`n0 = 2j_0 + 1`, `n1 = 2j_1 + 1`,
`lim = 2j_0 + 3`): the other four indices run over `0..j_0`. -/
def chk2 (tab : List UnitData) (lim n0 n1 : Int) : Int → List (List (List (List Cell))) → Bool
  | n, [] => n == lim
  | n, c :: l => chk3 tab lim n0 n1 n 1 c && chk2 tab lim n0 n1 (n + 2) l

end Fermat.Thirteen.Six
