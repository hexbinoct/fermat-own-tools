import Fermat.Seventeen.Eight.Core

/-!
# The check behind the list of small units (exponent 17)

`Fermat/Seventeen/Eight/Units.lean` needs: every number with eight components whose trace form
is at most 136 and whose norm is `±1` is a signed product of powers of the seven units
`η₂, …, η₈`. There are 70,066 nonzero numbers with `T ≤ 136`, 5,906 of them units (computed,
`experiments/path_x_units_cert.py`). Up to sign and conjugation it is enough to look at the
numbers whose first component is the largest in absolute value: 9,078 numbers, 923 units.

This file defines what the kernel evaluates; it imports only the type, so that the generated
files with the tables (`UnitTab*.lean`) are checked without Mathlib loaded.

* `Entry`: a number, a sign and seven exponents; `entryOK` computes the signed product and
  compares.
* `leafOK tab x`: `T x > 136`, or the norm of `x` is not `±1`, or `x` is in the table.
* `lev3 … lev8`: the search. With `k` components fixed (sum `s`, sum of squares `q`) the trace
  form of every completion is at least `17·((2k+1)·q − 2s²)/(2k+1)`; when that exceeds 136 the
  branch is closed (`prune`), otherwise the next component runs over `−x0, …, x0`.
* `chk3 tab x0 x1 x2`: everything below the first three components.

That the search is sound (a number that passes is really settled) is proved in `Units.lean`.
-/

namespace Fermat.Seventeen.Eight

/-- `η₂ = t₁`. -/
def η2 : R8 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
/-- `η₃ = 1 + t₂`. -/
def η3 : R8 := ⟨-1, -1, -1, -1, -1, -1, 0, -1⟩
/-- `η₄ = t₁ + t₃`. -/
def η4 : R8 := ⟨1, 1, 0, 0, 0, 0, 0, 0⟩
/-- `η₅ = 1 + t₂ + t₄`. -/
def η5 : R8 := ⟨-1, -1, -1, -1, 0, -1, 0, -1⟩
/-- `η₆ = t₁ + t₃ + t₅`. -/
def η6 : R8 := ⟨1, 1, 0, 0, 0, 1, 0, 0⟩
/-- `η₇ = 1 + t₂ + t₄ + t₆`. -/
def η7 : R8 := ⟨-1, -1, -1, -1, 0, -1, 0, 0⟩
/-- `η₈ = t₁ + t₃ + t₅ + t₇`. -/
def η8 : R8 := ⟨1, 1, 0, 1, 0, 1, 0, 0⟩
/-- The inverse of `η₂`. -/
def η2i : R8 := ⟨0, -1, 0, -1, 0, 0, -1, -1⟩
/-- The inverse of `η₃`. -/
def η3i : R8 := ⟨0, 1, 1, 0, 0, 0, 1, 0⟩
/-- The inverse of `η₄`. -/
def η4i : R8 := ⟨0, 0, 0, 0, -1, -1, 0, 0⟩
/-- The inverse of `η₅`. -/
def η5i : R8 := ⟨-1, 0, -1, 0, 0, -1, -1, -1⟩
/-- The inverse of `η₆`. -/
def η6i : R8 := ⟨-1, -1, -1, -1, -1, 0, -1, -1⟩
/-- The inverse of `η₇`. -/
def η7i : R8 := ⟨-1, 0, -1, -1, -1, -1, -1, 0⟩
/-- The inverse of `η₈`. -/
def η8i : R8 := ⟨0, 0, -1, 0, 0, 0, 0, 0⟩

/-- A power with a natural exponent, by repeated multiplication. -/
def npw (g : R8) : Nat → R8
  | 0 => 1
  | n + 1 => npw g n * g

/-- A power with an integer exponent, of a number `g` whose inverse `gi` is given. -/
def zpw (g gi : R8) (e : Int) : R8 := if 0 ≤ e then npw g e.toNat else npw gi (-e).toNat

/-- A line of a table: the number `x`, a sign (`neg = true` for `−`) and the exponents of
`η₂, …, η₈`. -/
structure Entry where
  x : R8
  neg : Bool
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  a6 : Int
  a7 : Int
  a8 : Int

/-- The product `η₂^a₂ ⋯ η₈^a₈` of a line. -/
def word (e : Entry) : R8 :=
  zpw η2 η2i e.a2 * zpw η3 η3i e.a3 * zpw η4 η4i e.a4 * zpw η5 η5i e.a5 * zpw η6 η6i e.a6 *
    zpw η7 η7i e.a7 * zpw η8 η8i e.a8

/-- The line is correct: `x = ± η₂^a₂ ⋯ η₈^a₈`. -/
def entryOK (e : Entry) : Bool := (if e.neg then -(word e) else word e) == e.x

/-- Every line of a table is correct. -/
def entriesOK : List Entry → Bool
  | [] => true
  | e :: l => entryOK e && entriesOK l

theorem entriesOK_append (a b : List Entry) :
    entriesOK (a ++ b) = (entriesOK a && entriesOK b) := by
  induction a with
  | nil => rfl
  | cons e l ih => simp only [List.cons_append, entriesOK, ih, Bool.and_assoc]

/-- The number `x` is in the table. -/
def hasX : List Entry → R8 → Bool
  | [], _ => false
  | e :: l, x => e.x == x || hasX l x

/-- A number is settled: its trace form exceeds 136, or its norm is not `±1`, or it is in the
table. -/
def leafOK (tab : List Entry) (x : R8) : Bool :=
  decide (136 < T x) || (nmf x).natAbs != 1 || hasX tab x

/-- The whole numbers `b − n + 1, …, b`. -/
def rngAux (b : Int) : Nat → List Int
  | 0 => []
  | n + 1 => (b - n) :: rngAux b n

/-- The whole numbers from `−b` to `b`. -/
def rng (b : Int) : List Int := rngAux b (2 * b.toNat + 1)

/-- With components of sum `s` and sum of squares `q` fixed, `k1 = 2k + 1` for `k` fixed
components: every completion has trace form above 136. -/
def prune (k1 s q : Int) : Bool := decide (136 * k1 < 17 * (k1 * q - 2 * (s * s)))

/-- Every element of the list passes. -/
def allL (f : Int → Bool) : List Int → Bool
  | [] => true
  | a :: l => f a && allL f l

def lev7 (tab : List Entry) (x0 x1 x2 x3 x4 x5 x6 s q : Int) : Bool :=
  prune 15 s q || allL (fun a => leafOK tab ⟨x0, x1, x2, x3, x4, x5, x6, a⟩) (rng x0)

def lev6 (tab : List Entry) (x0 x1 x2 x3 x4 x5 s q : Int) : Bool :=
  prune 13 s q || allL (fun a => lev7 tab x0 x1 x2 x3 x4 x5 a (s + a) (q + a * a)) (rng x0)

def lev5 (tab : List Entry) (x0 x1 x2 x3 x4 s q : Int) : Bool :=
  prune 11 s q || allL (fun a => lev6 tab x0 x1 x2 x3 x4 a (s + a) (q + a * a)) (rng x0)

def lev4 (tab : List Entry) (x0 x1 x2 x3 s q : Int) : Bool :=
  prune 9 s q || allL (fun a => lev5 tab x0 x1 x2 x3 a (s + a) (q + a * a)) (rng x0)

def lev3 (tab : List Entry) (x0 x1 x2 s q : Int) : Bool :=
  prune 7 s q || allL (fun a => lev4 tab x0 x1 x2 a (s + a) (q + a * a)) (rng x0)

/-- Everything below the first three components `x0, x1, x2`: every number
`(x0, x1, x2, x3, …, x7)` with `|x_i| ≤ x0` is settled. -/
def chk3 (tab : List Entry) (x0 x1 x2 : Int) : Bool :=
  lev3 tab x0 x1 x2 (x0 + x1 + x2) (x0 * x0 + x1 * x1 + x2 * x2)

/-- Everything below the first two components, the third running over a list. -/
def chk3all (tab : List Entry) (x0 x1 : Int) : List Int → Bool
  | [] => true
  | a :: l => chk3 tab x0 x1 a && chk3all tab x0 x1 l

/-- A list of blocks: first two components, the table of the units of the block. Each table is
correct and each block is settled. -/
def chk2all : List (Int × Int × List Entry) → Bool
  | [] => true
  | (x0, x1, tab) :: l => entriesOK tab && chk3all tab x0 x1 (rng x0) && chk2all l

theorem rng_one : rng 1 = [-1, 0, 1] := by decide
theorem rng_two : rng 2 = [-2, -1, 0, 1, 2] := by decide
theorem rng_three : rng 3 = [-3, -2, -1, 0, 1, 2, 3] := by decide
theorem rng_four : rng 4 = [-4, -3, -2, -1, 0, 1, 2, 3, 4] := by decide

end Fermat.Seventeen.Eight
