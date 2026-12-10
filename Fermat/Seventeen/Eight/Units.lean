import Fermat.Seventeen.Eight.Basic
import Fermat.Seventeen.Eight.UnitTabAll

/-!
# The units of the numbers with eight components

The numbers are the octuples of integers of `Fermat/Seventeen/Eight/Basic.lean`
(`(x0, …, x7) = x0·t₁ + x1·t₃ + x2·t₈ + x3·t₇ + x4·t₄ + x5·t₅ + x6·t₂ + x7·t₆`, with
`1 = (−1, …, −1)`). Everything in this file is built from whole numbers only: `ℤ`, `ℕ`, the
octuples, and the group of octuples that have an inverse. No real numbers, no number fields, no
polynomials, no logarithms.

## What is proved

**`unit_eq`: every number with an inverse is
`± η₂^a₂ · η₃^a₃ · η₄^a₄ · η₅^a₅ · η₆^a₆ · η₇^a₇ · η₈^a₈`** with integers `a₂, …, a₈`, where

    η₂ = t₁,  η₃ = 1 + t₂,  η₄ = t₁ + t₃,  η₅ = 1 + t₂ + t₄,  η₆ = t₁ + t₃ + t₅,
    η₇ = 1 + t₂ + t₄ + t₆,  η₈ = t₁ + t₃ + t₅ + t₇

(the classical "circular" units: in the usual reading,
`η_k = (ζ^k − ζ^(−k)) / (ζ − ζ⁻¹) = ζ^(k−1) + ζ^(k−3) + … + ζ^(−(k−1))`).

This is classical: in the usual language it says that the circular units are all the units of
the real field of the 17th roots of unity, which is Dirichlet's unit theorem together with the
fact that the class number of that field is one. Neither is used: the proof below is a finite
computation, of the same shape as the one for six components at 13
(`Fermat/Thirteen/Six/Units.lean`), except that the list of the small units is found by a
search instead of the inspection of a box.

## How

**The reduction identity** (`reduction_identity`). There are seven units `s₁, …, s₇`, a unit `v`
(the multiplier) and whole numbers `k₁, …, k₇ > 0`, `c₀ > 0`, `A₁, …, A₇ ≥ 0`, `M > 0`, such
that for all octuples `u`, `y`, writing `σ` for the conjugation `sh`,

    c₀·T(u)·T(y) + Σ_i k_i · Σ_j [T(u·σ^j s_i) − T(u)]·T(σ^j v·y) + Σ_d A_d·T(u·σ^d y)
        = M·T(u·y),

with `i = 1..7`, `j = 0..7`, `d = 1..7`. It is an identity between integer polynomials in the
sixteen components. The reason it holds: `T(x)` is the sum of the eight conjugates of `x²`, so
for any `s` and `v`

    Σ_j [T(u·σ^j s) − T(u)]·T(σ^j v·y) = Σ_d [T(s·σ^d v) − T(v)]·T(u·σ^d y)

(`red_generic`: both sides, written out with the conjugates of `u²`, `s²`, `v²`, `y²`, are the
same sum of products; `red_aux1` … `red_aux7` are the seven cases, with the eight whole numbers
on the right computed), and `T(u)·T(y) = Σ_d T(u·σ^d y)` (`T_mul_T`). After that the identity is
linear arithmetic: the weights `k_i` make the coefficient of `T(u·σ^d y)` equal to `−c₀ − A_d`
with `A_d ≥ 0` for `d ≠ 0`. The units `s_i`, `v` and the weights were found by a linear
programme (`experiments/path_x_units_lp.py`) and made exact, in whole numbers, by
`experiments/path_x_units_cert.py`, which also prints the numbers of this file.

**Reduced units are small** (`T_mul_T_le`, `small_or_small`). If `u·w = 1` and none of the 56
units `σ^j s_i` lowers `T(u)`, every term on the left with `y = w` is `≥ 0`, and `T(1) = 8`, so
`c₀·T(u)·T(w) ≤ 8M`, that is `T(u)·T(w) ≤ 18742 < 137²`: one of `T(u)`, `T(w)` is at most 136.

**The list** (`good_of_small`). There are 70,066 nonzero octuples with `T ≤ 136`, 5,906 of them
with norm `±1` (computed, `experiments/path_x_units_cert.py`); a box around them has 43 million
points. So the check is organised differently from the one at 13.

* A conjugate of a standard unit is standard (`isStd_shU`, from the table `shTab` of the
  conjugates of the `η_k`), and so is its negative. Every octuple has a conjugate whose first
  component is the largest in absolute value (`good_of_small`); it or its negative is
  *canonical* (`Canon`: `|x_i| ≤ x0`). So only the canonical octuples have to be looked at:
  9,078 with `T ≤ 136`, of which 923 have norm `±1`.
* `17·x0² ≤ 3·T(x)` (`seventeen_sq_x0_le`), so `1 ≤ x0 ≤ 4`. For each of the 24 pairs
  `(x0, x1)` with `|x1| ≤ x0` (`blocks`, `exists_block`) the remaining components are
  enumerated by a search (`UnitCheck.lean`) that gives up a branch as soon as the components
  fixed so far force `T > 136` (`prune`; that this is right is `T_lower`, `lt_of_prune`), and
  otherwise looks the octuple up in the table of the block unless its norm is not `±1`. The
  kernel runs the search (`blocks_ok` in `UnitTabAll.lean`); `chk3_sound` and `chk2all_mem`
  say what a successful run means.
* Each line of a table is an octuple together with a sign and seven exponents, and the kernel
  checks that the octuple is that signed product of powers of the `η_k` (`entriesOK`);
  `exists_isStd_of_entryOK` turns a correct line into a standard unit.

**All units** (`unit_eq`). Induction on `T(u)`: if one of the 56 reducing units lowers `T`,
multiply by it (they are products of the `η_k` as well: `redTab`, `redTab_ok`) and use the
induction hypothesis; otherwise `u` or `u⁻¹` is on the list.
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Seventeen.Eight

/-! ### The reduction identity -/

/-- `T (u * s)` under a name of its own. The proofs by linear arithmetic below work with more
than a hundred numbers of this shape, and must tell them apart without unfolding the rule of
multiplication. -/
def TM (u s : R8) : ℤ := T (u * s)

theorem T_mul_eq (u s : R8) : T (u * s) = TM u s := rfl

/-- The product of two values of the trace form: `T u · T y = Σ_d T (u · σ^d y)`. Both sides are
sums of the 64 products of a conjugate of `u²` with a conjugate of `y²` (`tr_sq`). -/
theorem T_mul_T (u y : R8) :
    T u * T y = T (u * y) + T (u * sh y) + T (u * sh (sh y)) + T (u * sh (sh (sh y))) +
      T (u * sh (sh (sh (sh y)))) + T (u * sh (sh (sh (sh (sh y))))) +
      T (u * sh (sh (sh (sh (sh (sh y)))))) + T (u * sh (sh (sh (sh (sh (sh (sh y))))))) := by
  apply intCast_injective
  simp only [Int.cast_add, Int.cast_mul, ← tr_sq, map_mul, sh_eight]
  ring

/-- Moving the conjugations from one pair to the other:
`Σ_j T (u · σ^j s) · T (σ^j v · y) = Σ_d T (s · σ^d v) · T (u · σ^d y)`. Both sides are the sum of
the 512 products `σ^k u² · σ^(k+j) s² · σ^(l+j) v² · σ^l y²` (`tr_sq`). -/
theorem T_shift_sum (u s v y : R8) :
    T (u * s) * T (v * y) + T (u * sh s) * T (sh v * y) +
        T (u * sh (sh s)) * T (sh (sh v) * y) +
        T (u * sh (sh (sh s))) * T (sh (sh (sh v)) * y) +
        T (u * sh (sh (sh (sh s)))) * T (sh (sh (sh (sh v))) * y) +
        T (u * sh (sh (sh (sh (sh s))))) * T (sh (sh (sh (sh (sh v)))) * y) +
        T (u * sh (sh (sh (sh (sh (sh s)))))) * T (sh (sh (sh (sh (sh (sh v))))) * y) +
        T (u * sh (sh (sh (sh (sh (sh (sh s))))))) * T (sh (sh (sh (sh (sh (sh (sh v)))))) * y) =
      T (s * v) * T (u * y) + T (s * sh v) * T (u * sh y) +
        T (s * sh (sh v)) * T (u * sh (sh y)) +
        T (s * sh (sh (sh v))) * T (u * sh (sh (sh y))) +
        T (s * sh (sh (sh (sh v)))) * T (u * sh (sh (sh (sh y)))) +
        T (s * sh (sh (sh (sh (sh v))))) * T (u * sh (sh (sh (sh (sh y))))) +
        T (s * sh (sh (sh (sh (sh (sh v)))))) * T (u * sh (sh (sh (sh (sh (sh y)))))) +
        T (s * sh (sh (sh (sh (sh (sh (sh v))))))) *
          T (u * sh (sh (sh (sh (sh (sh (sh y))))))) := by
  apply intCast_injective
  simp only [Int.cast_add, Int.cast_mul, ← tr_sq, map_mul, sh_eight]
  ring

/-- **One reducing unit against the multiplier.** For any `s` and `v`, with conjugates
`s_j = σ^j s`, `v_j = σ^j v` and the whole numbers `d_k = T (s · σ^k v) − T v`:

    Σ_j [T (u · s_j) − T u] · T (v_j · y) = Σ_k d_k · T (u · σ^k y).

The conjugates and the eight numbers are parameters, so that for explicit `s` and `v` the three
hypotheses are closed statements, checked by computation. -/
theorem red_generic {s0 s1 s2 s3 s4 s5 s6 s7 v0 v1 v2 v3 v4 v5 v6 v7 : R8}
    {d0 d1 d2 d3 d4 d5 d6 d7 : ℤ}
    (hs : s1 = sh s0 ∧ s2 = sh s1 ∧ s3 = sh s2 ∧ s4 = sh s3 ∧ s5 = sh s4 ∧ s6 = sh s5 ∧
      s7 = sh s6)
    (hv : v1 = sh v0 ∧ v2 = sh v1 ∧ v3 = sh v2 ∧ v4 = sh v3 ∧ v5 = sh v4 ∧ v6 = sh v5 ∧
      v7 = sh v6)
    (hd : T (s0 * v0) - T v0 = d0 ∧ T (s0 * v1) - T v0 = d1 ∧ T (s0 * v2) - T v0 = d2 ∧
      T (s0 * v3) - T v0 = d3 ∧ T (s0 * v4) - T v0 = d4 ∧ T (s0 * v5) - T v0 = d5 ∧
      T (s0 * v6) - T v0 = d6 ∧ T (s0 * v7) - T v0 = d7) (u y : R8) :
    (T (u * s0) - T u) * T (v0 * y) + (T (u * s1) - T u) * T (v1 * y) +
        (T (u * s2) - T u) * T (v2 * y) + (T (u * s3) - T u) * T (v3 * y) +
        (T (u * s4) - T u) * T (v4 * y) + (T (u * s5) - T u) * T (v5 * y) +
        (T (u * s6) - T u) * T (v6 * y) + (T (u * s7) - T u) * T (v7 * y) =
      d0 * T (u * y) + d1 * T (u * sh y) + d2 * T (u * sh (sh y)) +
        d3 * T (u * sh (sh (sh y))) + d4 * T (u * sh (sh (sh (sh y)))) +
        d5 * T (u * sh (sh (sh (sh (sh y))))) + d6 * T (u * sh (sh (sh (sh (sh (sh y)))))) +
        d7 * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hd
  have h1 := T_shift_sum u s0 v0 y
  have h2 := T_mul_T y v0
  have h3 := T_mul_T u y
  simp only [mul_comm y] at h2
  simp only [T_mul_eq] at h1 h2 h3 ⊢
  linear_combination h1 + T u * h2 - T v0 * h3

/-- The first reducing unit `s1 = ⟨0, -1, -3, -3, -1, -2, -1, -3⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s1 * sh^d v) - T v`, `d = 0, …, 7`. -/
theorem red_aux1 (u y : R8) :
    (T (u * ⟨0, -1, -3, -3, -1, -2, -1, -3⟩) - T u) *
          T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
      (T (u * ⟨-3, 0, -1, -3, -3, -1, -2, -1⟩) - T u) *
          T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
      (T (u * ⟨-1, -3, 0, -1, -3, -3, -1, -2⟩) - T u) *
          T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
      (T (u * ⟨-2, -1, -3, 0, -1, -3, -3, -1⟩) - T u) *
          T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
      (T (u * ⟨-1, -2, -1, -3, 0, -1, -3, -3⟩) - T u) *
          T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
      (T (u * ⟨-3, -1, -2, -1, -3, 0, -1, -3⟩) - T u) *
          T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
      (T (u * ⟨-3, -3, -1, -2, -1, -3, 0, -1⟩) - T u) *
          T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
      (T (u * ⟨-1, -3, -3, -1, -2, -1, -3, 0⟩) - T u) *
          T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y) =
      1566372460 * T (u * y) +
      3937939 * T (u * sh y) +
      (-8579960) * T (u * sh (sh y)) +
      (-4249448) * T (u * sh (sh (sh y))) +
      81133511 * T (u * sh (sh (sh (sh y)))) +
      (-6873823) * T (u * sh (sh (sh (sh (sh y))))) +
      (-3011151) * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      (-8365624) * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The second reducing unit `s2 = ⟨0, 0, -1, -1, 0, -1, 0, -1⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s2 * sh^d v) - T v`, `d = 0, …, 7`. -/
theorem red_aux2 (u y : R8) :
    (T (u * ⟨0, 0, -1, -1, 0, -1, 0, -1⟩) - T u) *
          T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
      (T (u * ⟨-1, 0, 0, -1, -1, 0, -1, 0⟩) - T u) *
          T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
      (T (u * ⟨0, -1, 0, 0, -1, -1, 0, -1⟩) - T u) *
          T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
      (T (u * ⟨-1, 0, -1, 0, 0, -1, -1, 0⟩) - T u) *
          T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
      (T (u * ⟨0, -1, 0, -1, 0, 0, -1, -1⟩) - T u) *
          T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
      (T (u * ⟨-1, 0, -1, 0, -1, 0, 0, -1⟩) - T u) *
          T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
      (T (u * ⟨-1, -1, 0, -1, 0, -1, 0, 0⟩) - T u) *
          T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
      (T (u * ⟨0, -1, -1, 0, -1, 0, -1, 0⟩) - T u) *
          T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y) =
      258213946 * T (u * y) +
      (-5954868) * T (u * sh y) +
      (-6747850) * T (u * sh (sh y)) +
      2351247 * T (u * sh (sh (sh y))) +
      (-6485744) * T (u * sh (sh (sh (sh y)))) +
      (-2836677) * T (u * sh (sh (sh (sh (sh y))))) +
      (-4936058) * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      21284708 * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The third reducing unit `s3 = ⟨-1, -1, -3, -3, -2, -2, -1, -2⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s3 * sh^d v) - T v`, `d = 0, …, 7`. -/
theorem red_aux3 (u y : R8) :
    (T (u * ⟨-1, -1, -3, -3, -2, -2, -1, -2⟩) - T u) *
          T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
      (T (u * ⟨-2, -1, -1, -3, -3, -2, -2, -1⟩) - T u) *
          T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
      (T (u * ⟨-1, -2, -1, -1, -3, -3, -2, -2⟩) - T u) *
          T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
      (T (u * ⟨-2, -1, -2, -1, -1, -3, -3, -2⟩) - T u) *
          T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
      (T (u * ⟨-2, -2, -1, -2, -1, -1, -3, -3⟩) - T u) *
          T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
      (T (u * ⟨-3, -2, -2, -1, -2, -1, -1, -3⟩) - T u) *
          T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
      (T (u * ⟨-3, -3, -2, -2, -1, -2, -1, -1⟩) - T u) *
          T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
      (T (u * ⟨-1, -3, -3, -2, -2, -1, -2, -1⟩) - T u) *
          T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y) =
      883245609 * T (u * y) +
      83346938 * T (u * sh y) +
      (-8288587) * T (u * sh (sh y)) +
      (-6139481) * T (u * sh (sh (sh y))) +
      (-5809528) * T (u * sh (sh (sh (sh y)))) +
      (-7301397) * T (u * sh (sh (sh (sh (sh y))))) +
      (-6234545) * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      4807295 * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The fourth reducing unit `s4 = ⟨0, -1, -2, -2, -1, -1, 0, -2⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s4 * sh^d v) - T v`, `d = 0, …, 7`. -/
theorem red_aux4 (u y : R8) :
    (T (u * ⟨0, -1, -2, -2, -1, -1, 0, -2⟩) - T u) *
          T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
      (T (u * ⟨-2, 0, -1, -2, -2, -1, -1, 0⟩) - T u) *
          T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
      (T (u * ⟨0, -2, 0, -1, -2, -2, -1, -1⟩) - T u) *
          T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
      (T (u * ⟨-1, 0, -2, 0, -1, -2, -2, -1⟩) - T u) *
          T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
      (T (u * ⟨-1, -1, 0, -2, 0, -1, -2, -2⟩) - T u) *
          T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
      (T (u * ⟨-2, -1, -1, 0, -2, 0, -1, -2⟩) - T u) *
          T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
      (T (u * ⟨-2, -2, -1, -1, 0, -2, 0, -1⟩) - T u) *
          T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
      (T (u * ⟨-1, -2, -2, -1, -1, 0, -2, 0⟩) - T u) *
          T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y) =
      763838033 * T (u * y) +
      3064811 * T (u * sh y) +
      (-7231324) * T (u * sh (sh y)) +
      30735456 * T (u * sh (sh (sh y))) +
      (-5300787) * T (u * sh (sh (sh (sh y)))) +
      4586209 * T (u * sh (sh (sh (sh (sh y))))) +
      (-7854799) * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      (-8068319) * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The fifth reducing unit `s5 = ⟨0, -2, -6, -6, -3, -4, -1, -5⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s5 * sh^d v) - T v`, `d = 0, …, 7`. -/
theorem red_aux5 (u y : R8) :
    (T (u * ⟨0, -2, -6, -6, -3, -4, -1, -5⟩) - T u) *
          T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
      (T (u * ⟨-5, 0, -2, -6, -6, -3, -4, -1⟩) - T u) *
          T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
      (T (u * ⟨-1, -5, 0, -2, -6, -6, -3, -4⟩) - T u) *
          T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
      (T (u * ⟨-4, -1, -5, 0, -2, -6, -6, -3⟩) - T u) *
          T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
      (T (u * ⟨-3, -4, -1, -5, 0, -2, -6, -6⟩) - T u) *
          T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
      (T (u * ⟨-6, -3, -4, -1, -5, 0, -2, -6⟩) - T u) *
          T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
      (T (u * ⟨-6, -6, -3, -4, -1, -5, 0, -2⟩) - T u) *
          T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
      (T (u * ⟨-2, -6, -6, -3, -4, -1, -5, 0⟩) - T u) *
          T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y) =
      6335126122 * T (u * y) +
      (-8589934) * T (u * sh y) +
      2391012 * T (u * sh (sh y)) +
      (-939560) * T (u * sh (sh (sh y))) +
      (-3766371) * T (u * sh (sh (sh (sh y)))) +
      (-2387042) * T (u * sh (sh (sh (sh (sh y))))) +
      (-7938018) * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      (-5400785) * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The sixth reducing unit `s6 = ⟨0, -1, -5, -4, -2, -3, 0, -4⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s6 * sh^d v) - T v`, `d = 0, …, 7`. -/
theorem red_aux6 (u y : R8) :
    (T (u * ⟨0, -1, -5, -4, -2, -3, 0, -4⟩) - T u) *
          T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
      (T (u * ⟨-4, 0, -1, -5, -4, -2, -3, 0⟩) - T u) *
          T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
      (T (u * ⟨0, -4, 0, -1, -5, -4, -2, -3⟩) - T u) *
          T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
      (T (u * ⟨-3, 0, -4, 0, -1, -5, -4, -2⟩) - T u) *
          T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
      (T (u * ⟨-2, -3, 0, -4, 0, -1, -5, -4⟩) - T u) *
          T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
      (T (u * ⟨-4, -2, -3, 0, -4, 0, -1, -5⟩) - T u) *
          T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
      (T (u * ⟨-5, -4, -2, -3, 0, -4, 0, -1⟩) - T u) *
          T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
      (T (u * ⟨-1, -5, -4, -2, -3, 0, -4, 0⟩) - T u) *
          T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y) =
      4330578607 * T (u * y) +
      12022129 * T (u * sh y) +
      (-7152902) * T (u * sh (sh y)) +
      (-7132298) * T (u * sh (sh (sh y))) +
      14914526 * T (u * sh (sh (sh (sh y)))) +
      6746468 * T (u * sh (sh (sh (sh (sh y))))) +
      (-9069108) * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      1303714 * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The seventh reducing unit `s7 = ⟨-1, -2, -6, -6, -3, -4, -1, -5⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s7 * sh^d v) - T v`, `d = 0, …, 7`. -/
theorem red_aux7 (u y : R8) :
    (T (u * ⟨-1, -2, -6, -6, -3, -4, -1, -5⟩) - T u) *
          T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
      (T (u * ⟨-5, -1, -2, -6, -6, -3, -4, -1⟩) - T u) *
          T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
      (T (u * ⟨-1, -5, -1, -2, -6, -6, -3, -4⟩) - T u) *
          T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
      (T (u * ⟨-4, -1, -5, -1, -2, -6, -6, -3⟩) - T u) *
          T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
      (T (u * ⟨-3, -4, -1, -5, -1, -2, -6, -6⟩) - T u) *
          T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
      (T (u * ⟨-6, -3, -4, -1, -5, -1, -2, -6⟩) - T u) *
          T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
      (T (u * ⟨-6, -6, -3, -4, -1, -5, -1, -2⟩) - T u) *
          T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
      (T (u * ⟨-2, -6, -6, -3, -4, -1, -5, -1⟩) - T u) *
          T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y) =
      5470429070 * T (u * y) +
      9841577 * T (u * sh y) +
      (-7960211) * T (u * sh (sh y)) +
      (-7649060) * T (u * sh (sh (sh y))) +
      (-6028637) * T (u * sh (sh (sh (sh y)))) +
      (-2657095) * T (u * sh (sh (sh (sh (sh y))))) +
      14442100 * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      (-8516944) * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- **The reduction identity**, with multiplier `106581102786840`: an identity between integer
polynomials in the sixteen components of `u` and `y`. The 56 octuples multiplied with `u` are
the seven reducing units and their conjugates (`redTab_shifts`); the eight octuples multiplied
with `y` are the conjugates of the multiplier `v = ⟨24, 197, 704, 657, 322, 452, 93, 569⟩`. The term
`A₄ · T (u · σ⁴ y)` is absent because `A₄ = 0`. -/
theorem reduction_identity (u y : R8) :
    45493237651 * (T u * T y) +
      429 * ((T (u * ⟨0, -1, -3, -3, -1, -2, -1, -3⟩) - T u) *
            T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
        (T (u * ⟨-3, 0, -1, -3, -3, -1, -2, -1⟩) - T u) *
            T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
        (T (u * ⟨-1, -3, 0, -1, -3, -3, -1, -2⟩) - T u) *
            T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
        (T (u * ⟨-2, -1, -3, 0, -1, -3, -3, -1⟩) - T u) *
            T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
        (T (u * ⟨-1, -2, -1, -3, 0, -1, -3, -3⟩) - T u) *
            T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
        (T (u * ⟨-3, -1, -2, -1, -3, 0, -1, -3⟩) - T u) *
            T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
        (T (u * ⟨-3, -3, -1, -2, -1, -3, 0, -1⟩) - T u) *
            T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
        (T (u * ⟨-1, -3, -3, -1, -2, -1, -3, 0⟩) - T u) *
            T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y)) +
      2973 * ((T (u * ⟨0, 0, -1, -1, 0, -1, 0, -1⟩) - T u) *
            T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
        (T (u * ⟨-1, 0, 0, -1, -1, 0, -1, 0⟩) - T u) *
            T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
        (T (u * ⟨0, -1, 0, 0, -1, -1, 0, -1⟩) - T u) *
            T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
        (T (u * ⟨-1, 0, -1, 0, 0, -1, -1, 0⟩) - T u) *
            T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
        (T (u * ⟨0, -1, 0, -1, 0, 0, -1, -1⟩) - T u) *
            T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
        (T (u * ⟨-1, 0, -1, 0, -1, 0, 0, -1⟩) - T u) *
            T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
        (T (u * ⟨-1, -1, 0, -1, 0, -1, 0, 0⟩) - T u) *
            T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
        (T (u * ⟨0, -1, -1, 0, -1, 0, -1, 0⟩) - T u) *
            T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y)) +
      91 * ((T (u * ⟨-1, -1, -3, -3, -2, -2, -1, -2⟩) - T u) *
            T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
        (T (u * ⟨-2, -1, -1, -3, -3, -2, -2, -1⟩) - T u) *
            T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
        (T (u * ⟨-1, -2, -1, -1, -3, -3, -2, -2⟩) - T u) *
            T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
        (T (u * ⟨-2, -1, -2, -1, -1, -3, -3, -2⟩) - T u) *
            T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
        (T (u * ⟨-2, -2, -1, -2, -1, -1, -3, -3⟩) - T u) *
            T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
        (T (u * ⟨-3, -2, -2, -1, -2, -1, -1, -3⟩) - T u) *
            T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
        (T (u * ⟨-3, -3, -2, -2, -1, -2, -1, -1⟩) - T u) *
            T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
        (T (u * ⟨-1, -3, -3, -2, -2, -1, -2, -1⟩) - T u) *
            T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y)) +
      203 * ((T (u * ⟨0, -1, -2, -2, -1, -1, 0, -2⟩) - T u) *
            T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
        (T (u * ⟨-2, 0, -1, -2, -2, -1, -1, 0⟩) - T u) *
            T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
        (T (u * ⟨0, -2, 0, -1, -2, -2, -1, -1⟩) - T u) *
            T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
        (T (u * ⟨-1, 0, -2, 0, -1, -2, -2, -1⟩) - T u) *
            T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
        (T (u * ⟨-1, -1, 0, -2, 0, -1, -2, -2⟩) - T u) *
            T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
        (T (u * ⟨-2, -1, -1, 0, -2, 0, -1, -2⟩) - T u) *
            T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
        (T (u * ⟨-2, -2, -1, -1, 0, -2, 0, -1⟩) - T u) *
            T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
        (T (u * ⟨-1, -2, -2, -1, -1, 0, -2, 0⟩) - T u) *
            T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y)) +
      11530 * ((T (u * ⟨0, -2, -6, -6, -3, -4, -1, -5⟩) - T u) *
            T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
        (T (u * ⟨-5, 0, -2, -6, -6, -3, -4, -1⟩) - T u) *
            T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
        (T (u * ⟨-1, -5, 0, -2, -6, -6, -3, -4⟩) - T u) *
            T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
        (T (u * ⟨-4, -1, -5, 0, -2, -6, -6, -3⟩) - T u) *
            T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
        (T (u * ⟨-3, -4, -1, -5, 0, -2, -6, -6⟩) - T u) *
            T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
        (T (u * ⟨-6, -3, -4, -1, -5, 0, -2, -6⟩) - T u) *
            T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
        (T (u * ⟨-6, -6, -3, -4, -1, -5, 0, -2⟩) - T u) *
            T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
        (T (u * ⟨-2, -6, -6, -3, -4, -1, -5, 0⟩) - T u) *
            T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y)) +
      969 * ((T (u * ⟨0, -1, -5, -4, -2, -3, 0, -4⟩) - T u) *
            T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
        (T (u * ⟨-4, 0, -1, -5, -4, -2, -3, 0⟩) - T u) *
            T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
        (T (u * ⟨0, -4, 0, -1, -5, -4, -2, -3⟩) - T u) *
            T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
        (T (u * ⟨-3, 0, -4, 0, -1, -5, -4, -2⟩) - T u) *
            T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
        (T (u * ⟨-2, -3, 0, -4, 0, -1, -5, -4⟩) - T u) *
            T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
        (T (u * ⟨-4, -2, -3, 0, -4, 0, -1, -5⟩) - T u) *
            T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
        (T (u * ⟨-5, -4, -2, -3, 0, -4, 0, -1⟩) - T u) *
            T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
        (T (u * ⟨-1, -5, -4, -2, -3, 0, -4, 0⟩) - T u) *
            T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y)) +
      5049 * ((T (u * ⟨-1, -2, -6, -6, -3, -4, -1, -5⟩) - T u) *
            T (⟨24, 197, 704, 657, 322, 452, 93, 569⟩ * y) +
        (T (u * ⟨-5, -1, -2, -6, -6, -3, -4, -1⟩) - T u) *
            T (⟨569, 24, 197, 704, 657, 322, 452, 93⟩ * y) +
        (T (u * ⟨-1, -5, -1, -2, -6, -6, -3, -4⟩) - T u) *
            T (⟨93, 569, 24, 197, 704, 657, 322, 452⟩ * y) +
        (T (u * ⟨-4, -1, -5, -1, -2, -6, -6, -3⟩) - T u) *
            T (⟨452, 93, 569, 24, 197, 704, 657, 322⟩ * y) +
        (T (u * ⟨-3, -4, -1, -5, -1, -2, -6, -6⟩) - T u) *
            T (⟨322, 452, 93, 569, 24, 197, 704, 657⟩ * y) +
        (T (u * ⟨-6, -3, -4, -1, -5, -1, -2, -6⟩) - T u) *
            T (⟨657, 322, 452, 93, 569, 24, 197, 704⟩ * y) +
        (T (u * ⟨-6, -6, -3, -4, -1, -5, -1, -2⟩) - T u) *
            T (⟨704, 657, 322, 452, 93, 569, 24, 197⟩ * y) +
        (T (u * ⟨-2, -6, -6, -3, -4, -1, -5, -1⟩) - T u) *
            T (⟨197, 704, 657, 322, 452, 93, 569, 24⟩ * y)) +
      16854837 * T (u * sh y) +
      25042445 * T (u * sh (sh y)) +
      23340915 * T (u * sh (sh (sh y))) +
      23439260 * T (u * sh (sh (sh (sh (sh y))))) +
      30464646 * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      26385513 * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) =
      106581102786840 * T (u * y) := by
  have h0 := T_mul_T u y
  have h1 := red_aux1 u y
  have h2 := red_aux2 u y
  have h3 := red_aux3 u y
  have h4 := red_aux4 u y
  have h5 := red_aux5 u y
  have h6 := red_aux6 u y
  have h7 := red_aux7 u y
  simp only [T_mul_eq] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  linear_combination 45493237651 * h0 + 429 * h1 + 2973 * h2 + 91 * h3 +
    203 * h4 + 11530 * h5 + 969 * h6 + 5049 * h7

/-! ### The seven units and the words in them

The octuples `η2, …, η8`, their inverses `η2i, …, η8i`, the lines `Entry` of a table and the
check `entryOK` of a line are defined in `UnitCheck.lean`, without Mathlib. Here they become
elements of the group of numbers with an inverse. -/

theorem η2_eq : η2 = t1 := by decide
theorem η3_eq : η3 = 1 + t2 := by decide
theorem η4_eq : η4 = t1 + t3 := by decide
theorem η5_eq : η5 = 1 + t2 + t4 := by decide
theorem η6_eq : η6 = t1 + t3 + t5 := by decide
theorem η7_eq : η7 = 1 + t2 + t4 + t6 := by decide
theorem η8_eq : η8 = t1 + t3 + t5 + t7 := by decide

/-- The unit `η₂`. -/
def H2 : R8ˣ := ⟨η2, η2i, by decide, by decide⟩
/-- The unit `η₃`. -/
def H3 : R8ˣ := ⟨η3, η3i, by decide, by decide⟩
/-- The unit `η₄`. -/
def H4 : R8ˣ := ⟨η4, η4i, by decide, by decide⟩
/-- The unit `η₅`. -/
def H5 : R8ˣ := ⟨η5, η5i, by decide, by decide⟩
/-- The unit `η₆`. -/
def H6 : R8ˣ := ⟨η6, η6i, by decide, by decide⟩
/-- The unit `η₇`. -/
def H7 : R8ˣ := ⟨η7, η7i, by decide, by decide⟩
/-- The unit `η₈`. -/
def H8 : R8ˣ := ⟨η8, η8i, by decide, by decide⟩

@[simp] theorem val_H2 : (H2 : R8) = η2 := rfl
@[simp] theorem val_H3 : (H3 : R8) = η3 := rfl
@[simp] theorem val_H4 : (H4 : R8) = η4 := rfl
@[simp] theorem val_H5 : (H5 : R8) = η5 := rfl
@[simp] theorem val_H6 : (H6 : R8) = η6 := rfl
@[simp] theorem val_H7 : (H7 : R8) = η7 := rfl
@[simp] theorem val_H8 : (H8 : R8) = η8 := rfl
theorem val_H2_inv : ((H2⁻¹ : R8ˣ) : R8) = η2i := rfl
theorem val_H3_inv : ((H3⁻¹ : R8ˣ) : R8) = η3i := rfl
theorem val_H4_inv : ((H4⁻¹ : R8ˣ) : R8) = η4i := rfl
theorem val_H5_inv : ((H5⁻¹ : R8ˣ) : R8) = η5i := rfl
theorem val_H6_inv : ((H6⁻¹ : R8ˣ) : R8) = η6i := rfl
theorem val_H7_inv : ((H7⁻¹ : R8ˣ) : R8) = η7i := rfl
theorem val_H8_inv : ((H8⁻¹ : R8ˣ) : R8) = η8i := rfl

/-- A unit of the form `± η₂^a₂ · η₃^a₃ · η₄^a₄ · η₅^a₅ · η₆^a₆ · η₇^a₇ · η₈^a₈`. -/
def IsStd (u : R8ˣ) : Prop :=
  ∃ (ε : R8ˣ) (a2 a3 a4 a5 a6 a7 a8 : ℤ),
    (ε = 1 ∨ ε = -1) ∧ u = ε * H2 ^ a2 * H3 ^ a3 * H4 ^ a4 * H5 ^ a5 * H6 ^ a6 * H7 ^ a7 * H8 ^ a8

theorem isStd_one : IsStd 1 := ⟨1, 0, 0, 0, 0, 0, 0, 0, Or.inl rfl, by simp⟩

theorem isStd_neg_one : IsStd (-1) := ⟨-1, 0, 0, 0, 0, 0, 0, 0, Or.inr rfl, by simp⟩

theorem sign_mul_sign {ε ε' : R8ˣ} (h : ε = 1 ∨ ε = -1) (h' : ε' = 1 ∨ ε' = -1) :
    ε * ε' = 1 ∨ ε * ε' = -1 := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

/-- Multiplying two words, in any commutative group. -/
theorem word_mul_word {G : Type*} [CommGroup G] (ε ε' g2 g3 g4 g5 g6 g7 g8 : G)
    (a2 a3 a4 a5 a6 a7 a8 b2 b3 b4 b5 b6 b7 b8 : ℤ) :
    ε * g2 ^ a2 * g3 ^ a3 * g4 ^ a4 * g5 ^ a5 * g6 ^ a6 * g7 ^ a7 * g8 ^ a8 *
        (ε' * g2 ^ b2 * g3 ^ b3 * g4 ^ b4 * g5 ^ b5 * g6 ^ b6 * g7 ^ b7 * g8 ^ b8) =
      ε * ε' * g2 ^ (a2 + b2) * g3 ^ (a3 + b3) * g4 ^ (a4 + b4) * g5 ^ (a5 + b5) *
        g6 ^ (a6 + b6) * g7 ^ (a7 + b7) * g8 ^ (a8 + b8) := by
  simp only [zpow_add]
  ac_rfl

/-- The inverse of a word, in any commutative group. -/
theorem word_inv {G : Type*} [CommGroup G] (ε g2 g3 g4 g5 g6 g7 g8 : G)
    (a2 a3 a4 a5 a6 a7 a8 : ℤ) :
    (ε * g2 ^ a2 * g3 ^ a3 * g4 ^ a4 * g5 ^ a5 * g6 ^ a6 * g7 ^ a7 * g8 ^ a8)⁻¹ =
      ε⁻¹ * g2 ^ (-a2) * g3 ^ (-a3) * g4 ^ (-a4) * g5 ^ (-a5) * g6 ^ (-a6) * g7 ^ (-a7) *
        g8 ^ (-a8) := by
  simp only [mul_inv, zpow_neg]

theorem isStd_mul {u v : R8ˣ} (hu : IsStd u) (hv : IsStd v) : IsStd (u * v) := by
  obtain ⟨ε, a2, a3, a4, a5, a6, a7, a8, hε, hu⟩ := hu
  obtain ⟨ε', b2, b3, b4, b5, b6, b7, b8, hε', hv⟩ := hv
  refine ⟨ε * ε', a2 + b2, a3 + b3, a4 + b4, a5 + b5, a6 + b6, a7 + b7, a8 + b8,
    sign_mul_sign hε hε', ?_⟩
  rw [hu, hv, word_mul_word]

theorem isStd_inv {u : R8ˣ} (hu : IsStd u) : IsStd u⁻¹ := by
  obtain ⟨ε, a2, a3, a4, a5, a6, a7, a8, hε, rfl⟩ := hu
  have hεε : ε⁻¹ = ε := by
    rcases hε with rfl | rfl <;> simp
  refine ⟨ε, -a2, -a3, -a4, -a5, -a6, -a7, -a8, hε, ?_⟩
  rw [word_inv, hεε]

theorem isStd_neg {u : R8ˣ} (hu : IsStd u) : IsStd (-u) := by
  have h := isStd_mul isStd_neg_one hu
  rwa [neg_one_mul] at h

theorem isStd_pow {u : R8ˣ} (hu : IsStd u) (n : ℕ) : IsStd (u ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isStd_one
  | succ n ih => rw [pow_succ]; exact isStd_mul ih hu

theorem isStd_zpow {u : R8ˣ} (hu : IsStd u) (n : ℤ) : IsStd (u ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact isStd_pow hu m
  · rw [zpow_neg, zpow_natCast]; exact isStd_inv (isStd_pow hu m)

set_option maxRecDepth 8000 in
/-- The word with sign `−1` (if `neg`) or `1` and the seven exponents, as a unit. -/
def stdUnit (neg : Bool) (a2 a3 a4 a5 a6 a7 a8 : ℤ) : R8ˣ :=
  (if neg then -1 else 1) * H2 ^ a2 * H3 ^ a3 * H4 ^ a4 * H5 ^ a5 * H6 ^ a6 * H7 ^ a7 * H8 ^ a8

theorem isStd_stdUnit (neg : Bool) (a2 a3 a4 a5 a6 a7 a8 : ℤ) :
    IsStd (stdUnit neg a2 a3 a4 a5 a6 a7 a8) :=
  ⟨if neg then -1 else 1, a2, a3, a4, a5, a6, a7, a8, by cases neg <;> simp, rfl⟩

/-- The power by repeated multiplication of `UnitCheck.lean` is the power. -/
theorem npw_eq (g : R8) (n : ℕ) : npw g n = g ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ, ← ih]; rfl

theorem val_zpow (g : R8ˣ) (n : ℤ) :
    ((g ^ n : R8ˣ) : R8) = zpw (g : R8) ((g⁻¹ : R8ˣ) : R8) n := by
  unfold zpw
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Int.toNat_natCast, npw_eq]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, neg_neg, Int.toNat_natCast,
      npw_eq]

/-- The value of a word, in the form that `UnitCheck.lean` computes. -/
theorem val_stdUnit_aux (neg : Bool) (a2 a3 a4 a5 a6 a7 a8 : ℤ) :
    ((stdUnit neg a2 a3 a4 a5 a6 a7 a8 : R8ˣ) : R8) =
      (if neg then -1 else 1) * zpw η2 η2i a2 * zpw η3 η3i a3 * zpw η4 η4i a4 * zpw η5 η5i a5 *
        zpw η6 η6i a6 * zpw η7 η7i a7 * zpw η8 η8i a8 := by
  have hs : (((if neg then -1 else 1 : R8ˣ) : R8ˣ) : R8) = if neg then -1 else 1 := by
    cases neg <;> simp
  simp only [stdUnit, Units.val_mul, val_zpow, hs, val_H2, val_H3, val_H4, val_H5, val_H6,
    val_H7, val_H8, val_H2_inv, val_H3_inv, val_H4_inv, val_H5_inv, val_H6_inv, val_H7_inv,
    val_H8_inv]

/-- The value of the word of a line of a table. -/
theorem val_stdUnit (e : Entry) :
    ((stdUnit e.neg e.a2 e.a3 e.a4 e.a5 e.a6 e.a7 e.a8 : R8ˣ) : R8) =
      if e.neg then -(word e) else word e := by
  rw [val_stdUnit_aux]
  unfold word
  cases e.neg
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  · simp only [↓reduceIte, neg_mul, one_mul]

/-- **A correct line of a table is a standard unit.** -/
theorem exists_isStd_of_entryOK {e : Entry} (h : entryOK e = true) :
    ∃ u : R8ˣ, IsStd u ∧ (u : R8) = e.x := by
  refine ⟨stdUnit e.neg e.a2 e.a3 e.a4 e.a5 e.a6 e.a7 e.a8, isStd_stdUnit _ _ _ _ _ _ _ _, ?_⟩
  rw [val_stdUnit]
  exact beq_iff_eq.mp h

theorem entryOK_of_mem : ∀ {l : List Entry}, entriesOK l = true → ∀ e ∈ l, entryOK e = true
  | [], _, e, he => absurd he List.not_mem_nil
  | a :: l, h, e, he => by
    rw [entriesOK, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he'
    · exact h.1
    · exact entryOK_of_mem h.2 e he'

theorem exists_mem_of_hasX : ∀ {l : List Entry} {x : R8}, hasX l x = true → ∃ e ∈ l, e.x = x
  | [], _, h => by rw [hasX] at h; exact absurd h Bool.false_ne_true
  | a :: l, x, h => by
    rw [hasX, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, beq_iff_eq.mp h⟩
    · obtain ⟨e, he, hx⟩ := exists_mem_of_hasX h
      exact ⟨e, List.mem_cons_of_mem _ he, hx⟩

/-! ### The conjugate of a standard unit is standard -/

/-- The conjugation on the group of units. -/
def shU : R8ˣ →* R8ˣ := Units.map (sh : R8 →* R8)

@[simp] theorem val_shU (u : R8ˣ) : ((shU u : R8ˣ) : R8) = sh (u : R8) := rfl

theorem shU_neg_one : shU (-1) = -1 := by
  apply Units.ext
  rw [val_shU, Units.val_neg, Units.val_one, map_neg, map_one]

/-- The seven octuples of `shTab` are the conjugates of `η₂, …, η₈`. -/
theorem shTab_shifts : shTab.map Entry.x = [sh η2, sh η3, sh η4, sh η5, sh η6, sh η7, sh η8] := by
  decide

/-- The conjugates of the seven units are standard (the table `shTab`). -/
theorem isStd_shU_gen : IsStd (shU H2) ∧ IsStd (shU H3) ∧ IsStd (shU H4) ∧ IsStd (shU H5) ∧
    IsStd (shU H6) ∧ IsStd (shU H7) ∧ IsStd (shU H8) := by
  have key : ∀ e ∈ shTab, ∀ g : R8ˣ, sh (g : R8) = e.x → IsStd (shU g) := by
    intro e he g hg
    obtain ⟨w, hw, hx⟩ := exists_isStd_of_entryOK (entryOK_of_mem shTab_ok e he)
    have : shU g = w := Units.ext (by rw [val_shU, hg, hx])
    rw [this]
    exact hw
  have hs := shTab_shifts
  simp only [shTab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at key
  simp only [shTab, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hs
  obtain ⟨k2, k3, k4, k5, k6, k7, k8⟩ := key
  obtain ⟨e2, e3, e4, e5, e6, e7, e8⟩ := hs
  exact ⟨k2 H2 e2.symm, k3 H3 e3.symm, k4 H4 e4.symm, k5 H5 e5.symm, k6 H6 e6.symm,
    k7 H7 e7.symm, k8 H8 e8.symm⟩

/-- **The conjugate of a standard unit is standard.** -/
theorem isStd_shU {u : R8ˣ} (hu : IsStd u) : IsStd (shU u) := by
  obtain ⟨ε, a2, a3, a4, a5, a6, a7, a8, hε, rfl⟩ := hu
  obtain ⟨g2, g3, g4, g5, g6, g7, g8⟩ := isStd_shU_gen
  have hε' : IsStd (shU ε) := by
    rcases hε with rfl | rfl
    · rw [map_one]; exact isStd_one
    · rw [shU_neg_one]; exact isStd_neg_one
  simp only [map_mul, map_zpow]
  exact isStd_mul (isStd_mul (isStd_mul (isStd_mul (isStd_mul (isStd_mul (isStd_mul hε'
    (isStd_zpow g2 a2)) (isStd_zpow g3 a3)) (isStd_zpow g4 a4)) (isStd_zpow g5 a5))
    (isStd_zpow g6 a6)) (isStd_zpow g7 a7)) (isStd_zpow g8 a8)

/-- A number that is the value of a standard unit. -/
def Good (x : R8) : Prop := ∃ w : R8ˣ, IsStd w ∧ (w : R8) = x

theorem good_sh {x : R8} (h : Good x) : Good (sh x) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨shU w, isStd_shU hw, rfl⟩

theorem good_neg {x : R8} (h : Good x) : Good (-x) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨-w, isStd_neg hw, rfl⟩

/-- Back along the conjugation (seven more steps come round: `sh_eight`). -/
theorem good_of_sh {x : R8} (h : Good (sh x)) : Good x := by
  have h7 := good_sh (good_sh (good_sh (good_sh (good_sh (good_sh (good_sh h))))))
  rwa [sh_eight] at h7

theorem good_of_neg {x : R8} (h : Good (-x)) : Good x := by
  have h' := good_neg h
  rwa [neg_neg] at h'

/-- The 56 reducing units are seven units and their conjugates. -/
theorem redTab_shifts : redTab.map Entry.x =
    (([⟨0, -1, -3, -3, -1, -2, -1, -3⟩, ⟨0, 0, -1, -1, 0, -1, 0, -1⟩,
      ⟨-1, -1, -3, -3, -2, -2, -1, -2⟩, ⟨0, -1, -2, -2, -1, -1, 0, -2⟩,
      ⟨0, -2, -6, -6, -3, -4, -1, -5⟩, ⟨0, -1, -5, -4, -2, -3, 0, -4⟩,
      ⟨-1, -2, -6, -6, -3, -4, -1, -5⟩] : List R8).flatMap fun s =>
        [s, sh s, sh (sh s), sh (sh (sh s)), sh (sh (sh (sh s))), sh (sh (sh (sh (sh s)))),
          sh (sh (sh (sh (sh (sh s))))), sh (sh (sh (sh (sh (sh (sh s))))))]) := by
  decide +kernel

/-! ### Reduced units are small -/

/-- **Reduced units are small**: if none of the 56 reducing units lowers `T u`, then
`T u · T u⁻¹ ≤ 18742`. -/
theorem T_mul_T_le {u w : R8} (huw : u * w = 1) (h : ∀ t ∈ redTab, T u ≤ T (u * t.x)) :
    T u * T w ≤ 18742 := by
  have key := reduction_identity u w
  have e1 : T (u * w) = 8 := by rw [huw, T_one]
  simp only [redTab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at h
  simp only [T_mul_eq] at key e1 h
  obtain ⟨h00, h01, h02, h03, h04, h05, h06, h07, h10, h11, h12, h13, h14, h15, h16, h17, h20,
    h21, h22, h23, h24, h25, h26, h27, h30, h31, h32, h33, h34, h35, h36, h37, h40, h41, h42, h43,
    h44, h45, h46, h47, h50, h51, h52, h53, h54, h55, h56, h57, h60, h61, h62, h63, h64, h65, h66,
    h67⟩ := h
  have a00 : 0 ≤ (TM u ⟨0, -1, -3, -3, -1, -2, -1, -3⟩ - T u) *
      TM ⟨24, 197, 704, 657, 322, 452, 93, 569⟩ w :=
    mul_nonneg (sub_nonneg.2 h00) (T_nonneg _)
  have a01 : 0 ≤ (TM u ⟨-3, 0, -1, -3, -3, -1, -2, -1⟩ - T u) *
      TM ⟨569, 24, 197, 704, 657, 322, 452, 93⟩ w :=
    mul_nonneg (sub_nonneg.2 h01) (T_nonneg _)
  have a02 : 0 ≤ (TM u ⟨-1, -3, 0, -1, -3, -3, -1, -2⟩ - T u) *
      TM ⟨93, 569, 24, 197, 704, 657, 322, 452⟩ w :=
    mul_nonneg (sub_nonneg.2 h02) (T_nonneg _)
  have a03 : 0 ≤ (TM u ⟨-2, -1, -3, 0, -1, -3, -3, -1⟩ - T u) *
      TM ⟨452, 93, 569, 24, 197, 704, 657, 322⟩ w :=
    mul_nonneg (sub_nonneg.2 h03) (T_nonneg _)
  have a04 : 0 ≤ (TM u ⟨-1, -2, -1, -3, 0, -1, -3, -3⟩ - T u) *
      TM ⟨322, 452, 93, 569, 24, 197, 704, 657⟩ w :=
    mul_nonneg (sub_nonneg.2 h04) (T_nonneg _)
  have a05 : 0 ≤ (TM u ⟨-3, -1, -2, -1, -3, 0, -1, -3⟩ - T u) *
      TM ⟨657, 322, 452, 93, 569, 24, 197, 704⟩ w :=
    mul_nonneg (sub_nonneg.2 h05) (T_nonneg _)
  have a06 : 0 ≤ (TM u ⟨-3, -3, -1, -2, -1, -3, 0, -1⟩ - T u) *
      TM ⟨704, 657, 322, 452, 93, 569, 24, 197⟩ w :=
    mul_nonneg (sub_nonneg.2 h06) (T_nonneg _)
  have a07 : 0 ≤ (TM u ⟨-1, -3, -3, -1, -2, -1, -3, 0⟩ - T u) *
      TM ⟨197, 704, 657, 322, 452, 93, 569, 24⟩ w :=
    mul_nonneg (sub_nonneg.2 h07) (T_nonneg _)
  have a10 : 0 ≤ (TM u ⟨0, 0, -1, -1, 0, -1, 0, -1⟩ - T u) *
      TM ⟨24, 197, 704, 657, 322, 452, 93, 569⟩ w :=
    mul_nonneg (sub_nonneg.2 h10) (T_nonneg _)
  have a11 : 0 ≤ (TM u ⟨-1, 0, 0, -1, -1, 0, -1, 0⟩ - T u) *
      TM ⟨569, 24, 197, 704, 657, 322, 452, 93⟩ w :=
    mul_nonneg (sub_nonneg.2 h11) (T_nonneg _)
  have a12 : 0 ≤ (TM u ⟨0, -1, 0, 0, -1, -1, 0, -1⟩ - T u) *
      TM ⟨93, 569, 24, 197, 704, 657, 322, 452⟩ w :=
    mul_nonneg (sub_nonneg.2 h12) (T_nonneg _)
  have a13 : 0 ≤ (TM u ⟨-1, 0, -1, 0, 0, -1, -1, 0⟩ - T u) *
      TM ⟨452, 93, 569, 24, 197, 704, 657, 322⟩ w :=
    mul_nonneg (sub_nonneg.2 h13) (T_nonneg _)
  have a14 : 0 ≤ (TM u ⟨0, -1, 0, -1, 0, 0, -1, -1⟩ - T u) *
      TM ⟨322, 452, 93, 569, 24, 197, 704, 657⟩ w :=
    mul_nonneg (sub_nonneg.2 h14) (T_nonneg _)
  have a15 : 0 ≤ (TM u ⟨-1, 0, -1, 0, -1, 0, 0, -1⟩ - T u) *
      TM ⟨657, 322, 452, 93, 569, 24, 197, 704⟩ w :=
    mul_nonneg (sub_nonneg.2 h15) (T_nonneg _)
  have a16 : 0 ≤ (TM u ⟨-1, -1, 0, -1, 0, -1, 0, 0⟩ - T u) *
      TM ⟨704, 657, 322, 452, 93, 569, 24, 197⟩ w :=
    mul_nonneg (sub_nonneg.2 h16) (T_nonneg _)
  have a17 : 0 ≤ (TM u ⟨0, -1, -1, 0, -1, 0, -1, 0⟩ - T u) *
      TM ⟨197, 704, 657, 322, 452, 93, 569, 24⟩ w :=
    mul_nonneg (sub_nonneg.2 h17) (T_nonneg _)
  have a20 : 0 ≤ (TM u ⟨-1, -1, -3, -3, -2, -2, -1, -2⟩ - T u) *
      TM ⟨24, 197, 704, 657, 322, 452, 93, 569⟩ w :=
    mul_nonneg (sub_nonneg.2 h20) (T_nonneg _)
  have a21 : 0 ≤ (TM u ⟨-2, -1, -1, -3, -3, -2, -2, -1⟩ - T u) *
      TM ⟨569, 24, 197, 704, 657, 322, 452, 93⟩ w :=
    mul_nonneg (sub_nonneg.2 h21) (T_nonneg _)
  have a22 : 0 ≤ (TM u ⟨-1, -2, -1, -1, -3, -3, -2, -2⟩ - T u) *
      TM ⟨93, 569, 24, 197, 704, 657, 322, 452⟩ w :=
    mul_nonneg (sub_nonneg.2 h22) (T_nonneg _)
  have a23 : 0 ≤ (TM u ⟨-2, -1, -2, -1, -1, -3, -3, -2⟩ - T u) *
      TM ⟨452, 93, 569, 24, 197, 704, 657, 322⟩ w :=
    mul_nonneg (sub_nonneg.2 h23) (T_nonneg _)
  have a24 : 0 ≤ (TM u ⟨-2, -2, -1, -2, -1, -1, -3, -3⟩ - T u) *
      TM ⟨322, 452, 93, 569, 24, 197, 704, 657⟩ w :=
    mul_nonneg (sub_nonneg.2 h24) (T_nonneg _)
  have a25 : 0 ≤ (TM u ⟨-3, -2, -2, -1, -2, -1, -1, -3⟩ - T u) *
      TM ⟨657, 322, 452, 93, 569, 24, 197, 704⟩ w :=
    mul_nonneg (sub_nonneg.2 h25) (T_nonneg _)
  have a26 : 0 ≤ (TM u ⟨-3, -3, -2, -2, -1, -2, -1, -1⟩ - T u) *
      TM ⟨704, 657, 322, 452, 93, 569, 24, 197⟩ w :=
    mul_nonneg (sub_nonneg.2 h26) (T_nonneg _)
  have a27 : 0 ≤ (TM u ⟨-1, -3, -3, -2, -2, -1, -2, -1⟩ - T u) *
      TM ⟨197, 704, 657, 322, 452, 93, 569, 24⟩ w :=
    mul_nonneg (sub_nonneg.2 h27) (T_nonneg _)
  have a30 : 0 ≤ (TM u ⟨0, -1, -2, -2, -1, -1, 0, -2⟩ - T u) *
      TM ⟨24, 197, 704, 657, 322, 452, 93, 569⟩ w :=
    mul_nonneg (sub_nonneg.2 h30) (T_nonneg _)
  have a31 : 0 ≤ (TM u ⟨-2, 0, -1, -2, -2, -1, -1, 0⟩ - T u) *
      TM ⟨569, 24, 197, 704, 657, 322, 452, 93⟩ w :=
    mul_nonneg (sub_nonneg.2 h31) (T_nonneg _)
  have a32 : 0 ≤ (TM u ⟨0, -2, 0, -1, -2, -2, -1, -1⟩ - T u) *
      TM ⟨93, 569, 24, 197, 704, 657, 322, 452⟩ w :=
    mul_nonneg (sub_nonneg.2 h32) (T_nonneg _)
  have a33 : 0 ≤ (TM u ⟨-1, 0, -2, 0, -1, -2, -2, -1⟩ - T u) *
      TM ⟨452, 93, 569, 24, 197, 704, 657, 322⟩ w :=
    mul_nonneg (sub_nonneg.2 h33) (T_nonneg _)
  have a34 : 0 ≤ (TM u ⟨-1, -1, 0, -2, 0, -1, -2, -2⟩ - T u) *
      TM ⟨322, 452, 93, 569, 24, 197, 704, 657⟩ w :=
    mul_nonneg (sub_nonneg.2 h34) (T_nonneg _)
  have a35 : 0 ≤ (TM u ⟨-2, -1, -1, 0, -2, 0, -1, -2⟩ - T u) *
      TM ⟨657, 322, 452, 93, 569, 24, 197, 704⟩ w :=
    mul_nonneg (sub_nonneg.2 h35) (T_nonneg _)
  have a36 : 0 ≤ (TM u ⟨-2, -2, -1, -1, 0, -2, 0, -1⟩ - T u) *
      TM ⟨704, 657, 322, 452, 93, 569, 24, 197⟩ w :=
    mul_nonneg (sub_nonneg.2 h36) (T_nonneg _)
  have a37 : 0 ≤ (TM u ⟨-1, -2, -2, -1, -1, 0, -2, 0⟩ - T u) *
      TM ⟨197, 704, 657, 322, 452, 93, 569, 24⟩ w :=
    mul_nonneg (sub_nonneg.2 h37) (T_nonneg _)
  have a40 : 0 ≤ (TM u ⟨0, -2, -6, -6, -3, -4, -1, -5⟩ - T u) *
      TM ⟨24, 197, 704, 657, 322, 452, 93, 569⟩ w :=
    mul_nonneg (sub_nonneg.2 h40) (T_nonneg _)
  have a41 : 0 ≤ (TM u ⟨-5, 0, -2, -6, -6, -3, -4, -1⟩ - T u) *
      TM ⟨569, 24, 197, 704, 657, 322, 452, 93⟩ w :=
    mul_nonneg (sub_nonneg.2 h41) (T_nonneg _)
  have a42 : 0 ≤ (TM u ⟨-1, -5, 0, -2, -6, -6, -3, -4⟩ - T u) *
      TM ⟨93, 569, 24, 197, 704, 657, 322, 452⟩ w :=
    mul_nonneg (sub_nonneg.2 h42) (T_nonneg _)
  have a43 : 0 ≤ (TM u ⟨-4, -1, -5, 0, -2, -6, -6, -3⟩ - T u) *
      TM ⟨452, 93, 569, 24, 197, 704, 657, 322⟩ w :=
    mul_nonneg (sub_nonneg.2 h43) (T_nonneg _)
  have a44 : 0 ≤ (TM u ⟨-3, -4, -1, -5, 0, -2, -6, -6⟩ - T u) *
      TM ⟨322, 452, 93, 569, 24, 197, 704, 657⟩ w :=
    mul_nonneg (sub_nonneg.2 h44) (T_nonneg _)
  have a45 : 0 ≤ (TM u ⟨-6, -3, -4, -1, -5, 0, -2, -6⟩ - T u) *
      TM ⟨657, 322, 452, 93, 569, 24, 197, 704⟩ w :=
    mul_nonneg (sub_nonneg.2 h45) (T_nonneg _)
  have a46 : 0 ≤ (TM u ⟨-6, -6, -3, -4, -1, -5, 0, -2⟩ - T u) *
      TM ⟨704, 657, 322, 452, 93, 569, 24, 197⟩ w :=
    mul_nonneg (sub_nonneg.2 h46) (T_nonneg _)
  have a47 : 0 ≤ (TM u ⟨-2, -6, -6, -3, -4, -1, -5, 0⟩ - T u) *
      TM ⟨197, 704, 657, 322, 452, 93, 569, 24⟩ w :=
    mul_nonneg (sub_nonneg.2 h47) (T_nonneg _)
  have a50 : 0 ≤ (TM u ⟨0, -1, -5, -4, -2, -3, 0, -4⟩ - T u) *
      TM ⟨24, 197, 704, 657, 322, 452, 93, 569⟩ w :=
    mul_nonneg (sub_nonneg.2 h50) (T_nonneg _)
  have a51 : 0 ≤ (TM u ⟨-4, 0, -1, -5, -4, -2, -3, 0⟩ - T u) *
      TM ⟨569, 24, 197, 704, 657, 322, 452, 93⟩ w :=
    mul_nonneg (sub_nonneg.2 h51) (T_nonneg _)
  have a52 : 0 ≤ (TM u ⟨0, -4, 0, -1, -5, -4, -2, -3⟩ - T u) *
      TM ⟨93, 569, 24, 197, 704, 657, 322, 452⟩ w :=
    mul_nonneg (sub_nonneg.2 h52) (T_nonneg _)
  have a53 : 0 ≤ (TM u ⟨-3, 0, -4, 0, -1, -5, -4, -2⟩ - T u) *
      TM ⟨452, 93, 569, 24, 197, 704, 657, 322⟩ w :=
    mul_nonneg (sub_nonneg.2 h53) (T_nonneg _)
  have a54 : 0 ≤ (TM u ⟨-2, -3, 0, -4, 0, -1, -5, -4⟩ - T u) *
      TM ⟨322, 452, 93, 569, 24, 197, 704, 657⟩ w :=
    mul_nonneg (sub_nonneg.2 h54) (T_nonneg _)
  have a55 : 0 ≤ (TM u ⟨-4, -2, -3, 0, -4, 0, -1, -5⟩ - T u) *
      TM ⟨657, 322, 452, 93, 569, 24, 197, 704⟩ w :=
    mul_nonneg (sub_nonneg.2 h55) (T_nonneg _)
  have a56 : 0 ≤ (TM u ⟨-5, -4, -2, -3, 0, -4, 0, -1⟩ - T u) *
      TM ⟨704, 657, 322, 452, 93, 569, 24, 197⟩ w :=
    mul_nonneg (sub_nonneg.2 h56) (T_nonneg _)
  have a57 : 0 ≤ (TM u ⟨-1, -5, -4, -2, -3, 0, -4, 0⟩ - T u) *
      TM ⟨197, 704, 657, 322, 452, 93, 569, 24⟩ w :=
    mul_nonneg (sub_nonneg.2 h57) (T_nonneg _)
  have a60 : 0 ≤ (TM u ⟨-1, -2, -6, -6, -3, -4, -1, -5⟩ - T u) *
      TM ⟨24, 197, 704, 657, 322, 452, 93, 569⟩ w :=
    mul_nonneg (sub_nonneg.2 h60) (T_nonneg _)
  have a61 : 0 ≤ (TM u ⟨-5, -1, -2, -6, -6, -3, -4, -1⟩ - T u) *
      TM ⟨569, 24, 197, 704, 657, 322, 452, 93⟩ w :=
    mul_nonneg (sub_nonneg.2 h61) (T_nonneg _)
  have a62 : 0 ≤ (TM u ⟨-1, -5, -1, -2, -6, -6, -3, -4⟩ - T u) *
      TM ⟨93, 569, 24, 197, 704, 657, 322, 452⟩ w :=
    mul_nonneg (sub_nonneg.2 h62) (T_nonneg _)
  have a63 : 0 ≤ (TM u ⟨-4, -1, -5, -1, -2, -6, -6, -3⟩ - T u) *
      TM ⟨452, 93, 569, 24, 197, 704, 657, 322⟩ w :=
    mul_nonneg (sub_nonneg.2 h63) (T_nonneg _)
  have a64 : 0 ≤ (TM u ⟨-3, -4, -1, -5, -1, -2, -6, -6⟩ - T u) *
      TM ⟨322, 452, 93, 569, 24, 197, 704, 657⟩ w :=
    mul_nonneg (sub_nonneg.2 h64) (T_nonneg _)
  have a65 : 0 ≤ (TM u ⟨-6, -3, -4, -1, -5, -1, -2, -6⟩ - T u) *
      TM ⟨657, 322, 452, 93, 569, 24, 197, 704⟩ w :=
    mul_nonneg (sub_nonneg.2 h65) (T_nonneg _)
  have a66 : 0 ≤ (TM u ⟨-6, -6, -3, -4, -1, -5, -1, -2⟩ - T u) *
      TM ⟨704, 657, 322, 452, 93, 569, 24, 197⟩ w :=
    mul_nonneg (sub_nonneg.2 h66) (T_nonneg _)
  have a67 : 0 ≤ (TM u ⟨-2, -6, -6, -3, -4, -1, -5, -1⟩ - T u) *
      TM ⟨197, 704, 657, 322, 452, 93, 569, 24⟩ w :=
    mul_nonneg (sub_nonneg.2 h67) (T_nonneg _)
  have b1 : 0 ≤ TM u (sh w) := T_nonneg _
  have b2 : 0 ≤ TM u (sh (sh w)) := T_nonneg _
  have b3 : 0 ≤ TM u (sh (sh (sh w))) := T_nonneg _
  have b5 : 0 ≤ TM u (sh (sh (sh (sh (sh w))))) := T_nonneg _
  have b6 : 0 ≤ TM u (sh (sh (sh (sh (sh (sh w)))))) := T_nonneg _
  have b7 : 0 ≤ TM u (sh (sh (sh (sh (sh (sh (sh w))))))) := T_nonneg _
  linarith

/-- So one of `T u`, `T u⁻¹` is at most 136. -/
theorem small_or_small {u w : R8} (huw : u * w = 1) (h : ∀ t ∈ redTab, T u ≤ T (u * t.x)) :
    T u ≤ 136 ∨ T w ≤ 136 := by
  have h1 := T_mul_T_le huw h
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  nlinarith [hcon.1, hcon.2]

/-! ### The search for the small units is sound

`UnitCheck.lean` defines a search (`chk3`, `lev3`, …, `lev7`, `leafOK`) and `UnitTab*.lean`
run it in the kernel (`blocks_ok`). Here: what a successful run means. -/

theorem mem_rngAux (a b : ℤ) : ∀ n : ℕ, a ∈ rngAux b n ↔ b - n < a ∧ a ≤ b
  | 0 => by
    simp only [rngAux, List.not_mem_nil, false_iff]
    omega
  | n + 1 => by
    rw [rngAux, List.mem_cons, mem_rngAux a b n]
    push_cast
    omega

/-- `rng b` is the list of the whole numbers from `−b` to `b`. -/
theorem mem_rng {a b : ℤ} (hb : 0 ≤ b) : a ∈ rng b ↔ -b ≤ a ∧ a ≤ b := by
  rw [rng, mem_rngAux]
  push_cast
  omega

theorem allL_iff (f : ℤ → Bool) : ∀ l : List ℤ, allL f l = true ↔ ∀ a ∈ l, f a = true
  | [] => by simp only [allL, List.not_mem_nil, false_imp_iff, implies_true]
  | a :: l => by rw [allL, Bool.and_eq_true, allL_iff f l, List.forall_mem_cons]

/-- **The bound behind the pruning.** Split the eight components into `k` fixed ones (sum `s`,
sum of squares `q`) and `m = 8 − k` others (sum `Y`, sum of squares `Q`, so `Y² ≤ m·Q`); write
`k1 = 2k + 1 = 17 − 2m`. Then `k1·T ≥ 17·(k1·q − 2s²)`, because

    m·[k1·T − 17·(k1·q − 2s²)] = 17·k1·(m·Q − Y²) + (k1·Y − 2m·s)². -/
theorem T_lower {k1 m s q Y Q : ℤ} (hm : 0 < m) (hk1 : k1 = 17 - 2 * m) (hk : 0 ≤ k1)
    (hCS : Y * Y ≤ m * Q) :
    17 * (k1 * q - 2 * (s * s)) ≤ k1 * (17 * (q + Q) - 2 * ((s + Y) * (s + Y))) := by
  have e : m * (k1 * (17 * (q + Q) - 2 * ((s + Y) * (s + Y))) - 17 * (k1 * q - 2 * (s * s))) =
      17 * k1 * (m * Q - Y * Y) + (k1 * Y - 2 * m * s) ^ 2 := by
    subst hk1
    ring
  have h1 : 0 ≤ m * (k1 * (17 * (q + Q) - 2 * ((s + Y) * (s + Y))) -
      17 * (k1 * q - 2 * (s * s))) := by
    rw [e]
    exact add_nonneg (mul_nonneg (mul_nonneg (by omega) hk) (sub_nonneg.2 hCS)) (sq_nonneg _)
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h1 hm)

/-- A branch that is pruned has no number with `T ≤ 136`. -/
theorem lt_of_prune {k1 m s q Y Q : ℤ} (hm : 0 < m) (hk1 : k1 = 17 - 2 * m) (hk : 0 < k1)
    (hCS : Y * Y ≤ m * Q) (hp : prune k1 s q = true) :
    136 < 17 * (q + Q) - 2 * ((s + Y) * (s + Y)) := by
  rw [prune, decide_eq_true_eq] at hp
  have h := T_lower (s := s) (q := q) hm hk1 hk.le hCS
  have h2 : k1 * 136 < k1 * (17 * (q + Q) - 2 * ((s + Y) * (s + Y))) := by
    rw [mul_comm k1 136]
    exact lt_of_lt_of_le hp h
  exact lt_of_mul_lt_mul_left h2 hk.le

theorem cs2 (a b : ℤ) :
    (a + b) * (a + b) ≤
      2 * (a * a + b * b) := by
  linarith [sq_nonneg (a - b)]

theorem cs3 (a b c : ℤ) :
    (a + b + c) * (a + b + c) ≤
      3 * (a * a + b * b + c * c) := by
  linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

theorem cs4 (a b c d : ℤ) :
    (a + b + c + d) * (a + b + c + d) ≤
      4 * (a * a + b * b + c * c + d * d) := by
  linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

theorem cs5 (a b c d e : ℤ) :
    (a + b + c + d + e) * (a + b + c + d + e) ≤
      5 * (a * a + b * b + c * c + d * d + e * e) := by
  linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d), sq_nonneg (c - e),
    sq_nonneg (d - e)]

theorem cs7 (a b c d e f g : ℤ) :
    (a + b + c + d + e + f + g) * (a + b + c + d + e + f + g) ≤
      7 * (a * a + b * b + c * c + d * d + e * e + f * f + g * g) := by
  linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (a - f), sq_nonneg (a - g), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e),
    sq_nonneg (b - f), sq_nonneg (b - g), sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (c - f),
    sq_nonneg (c - g), sq_nonneg (d - e), sq_nonneg (d - f), sq_nonneg (d - g), sq_nonneg (e - f),
    sq_nonneg (e - g), sq_nonneg (f - g)]

theorem leafOK_of_lt {tab : List Entry} {x : R8} (h : 136 < T x) : leafOK tab x = true := by
  rw [leafOK, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inl (Or.inl h)

/-- The search below 7 fixed components is sound. -/
theorem lev7_sound {tab : List Entry} {x0 x1 x2 x3 x4 x5 x6 : ℤ}
    (h : lev7 tab x0 x1 x2 x3 x4 x5 x6 (x0 + x1 + x2 + x3 + x4 + x5 + x6)
      (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 + x6 * x6) = true)
    (x7 : ℤ) (l7 : -x0 ≤ x7) (u7 : x7 ≤ x0) :
    leafOK tab ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ = true := by
  rw [lev7, Bool.or_eq_true] at h
  rcases h with h | h
  · apply leafOK_of_lt
    have e : T ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ =
        17 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 + x6 * x6 + x7 * x7) -
          2 * ((x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) *
            (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7)) := by
      simp only [T]
    rw [e]
    exact lt_of_prune (m := 1) (by omega) (by omega) (by omega) (one_mul _).ge h
  · exact (allL_iff _ _).mp h x7 ((mem_rng (by omega)).mpr ⟨l7, u7⟩)

/-- The search below 6 fixed components is sound. -/
theorem lev6_sound {tab : List Entry} {x0 x1 x2 x3 x4 x5 : ℤ}
    (h : lev6 tab x0 x1 x2 x3 x4 x5 (x0 + x1 + x2 + x3 + x4 + x5)
      (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5) = true)
    (x6 x7 : ℤ) (l6 : -x0 ≤ x6) (u6 : x6 ≤ x0) (l7 : -x0 ≤ x7) (u7 : x7 ≤ x0) :
    leafOK tab ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ = true := by
  rw [lev6, Bool.or_eq_true] at h
  rcases h with h | h
  · apply leafOK_of_lt
    have e : T ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ =
        17 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 + (x6 * x6 + x7 * x7)) -
          2 * ((x0 + x1 + x2 + x3 + x4 + x5 + (x6 + x7)) *
            (x0 + x1 + x2 + x3 + x4 + x5 + (x6 + x7))) := by
      simp only [T]
      ring
    rw [e]
    exact lt_of_prune (m := 2) (by omega) (by omega) (by omega) (cs2 x6 x7) h
  · exact lev7_sound ((allL_iff _ _).mp h x6 ((mem_rng (by omega)).mpr ⟨l6, u6⟩))
      x7 l7 u7

/-- The search below 5 fixed components is sound. -/
theorem lev5_sound {tab : List Entry} {x0 x1 x2 x3 x4 : ℤ}
    (h : lev5 tab x0 x1 x2 x3 x4 (x0 + x1 + x2 + x3 + x4)
      (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) = true)
    (x5 x6 x7 : ℤ) (l5 : -x0 ≤ x5) (u5 : x5 ≤ x0) (l6 : -x0 ≤ x6) (u6 : x6 ≤ x0)
    (l7 : -x0 ≤ x7) (u7 : x7 ≤ x0) :
    leafOK tab ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ = true := by
  rw [lev5, Bool.or_eq_true] at h
  rcases h with h | h
  · apply leafOK_of_lt
    have e : T ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ =
        17 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + (x5 * x5 + x6 * x6 + x7 * x7)) -
          2 * ((x0 + x1 + x2 + x3 + x4 + (x5 + x6 + x7)) *
            (x0 + x1 + x2 + x3 + x4 + (x5 + x6 + x7))) := by
      simp only [T]
      ring
    rw [e]
    exact lt_of_prune (m := 3) (by omega) (by omega) (by omega) (cs3 x5 x6 x7) h
  · exact lev6_sound ((allL_iff _ _).mp h x5 ((mem_rng (by omega)).mpr ⟨l5, u5⟩))
      x6 x7 l6 u6 l7 u7

/-- The search below 4 fixed components is sound. -/
theorem lev4_sound {tab : List Entry} {x0 x1 x2 x3 : ℤ}
    (h : lev4 tab x0 x1 x2 x3 (x0 + x1 + x2 + x3)
      (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3) = true)
    (x4 x5 x6 x7 : ℤ) (l4 : -x0 ≤ x4) (u4 : x4 ≤ x0) (l5 : -x0 ≤ x5) (u5 : x5 ≤ x0)
    (l6 : -x0 ≤ x6) (u6 : x6 ≤ x0) (l7 : -x0 ≤ x7) (u7 : x7 ≤ x0) :
    leafOK tab ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ = true := by
  rw [lev4, Bool.or_eq_true] at h
  rcases h with h | h
  · apply leafOK_of_lt
    have e : T ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ =
        17 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + (x4 * x4 + x5 * x5 + x6 * x6 + x7 * x7)) -
          2 * ((x0 + x1 + x2 + x3 + (x4 + x5 + x6 + x7)) *
            (x0 + x1 + x2 + x3 + (x4 + x5 + x6 + x7))) := by
      simp only [T]
      ring
    rw [e]
    exact lt_of_prune (m := 4) (by omega) (by omega) (by omega) (cs4 x4 x5 x6 x7) h
  · exact lev5_sound ((allL_iff _ _).mp h x4 ((mem_rng (by omega)).mpr ⟨l4, u4⟩))
      x5 x6 x7 l5 u5 l6 u6 l7 u7

/-- The search below 3 fixed components is sound. -/
theorem lev3_sound {tab : List Entry} {x0 x1 x2 : ℤ}
    (h : lev3 tab x0 x1 x2 (x0 + x1 + x2)
      (x0 * x0 + x1 * x1 + x2 * x2) = true)
    (x3 x4 x5 x6 x7 : ℤ) (l3 : -x0 ≤ x3) (u3 : x3 ≤ x0) (l4 : -x0 ≤ x4) (u4 : x4 ≤ x0)
    (l5 : -x0 ≤ x5) (u5 : x5 ≤ x0) (l6 : -x0 ≤ x6) (u6 : x6 ≤ x0) (l7 : -x0 ≤ x7) (u7 : x7 ≤ x0) :
    leafOK tab ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ = true := by
  rw [lev3, Bool.or_eq_true] at h
  rcases h with h | h
  · apply leafOK_of_lt
    have e : T ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ =
        17 * (x0 * x0 + x1 * x1 + x2 * x2 + (x3 * x3 + x4 * x4 + x5 * x5 + x6 * x6 + x7 * x7)) -
          2 * ((x0 + x1 + x2 + (x3 + x4 + x5 + x6 + x7)) *
            (x0 + x1 + x2 + (x3 + x4 + x5 + x6 + x7))) := by
      simp only [T]
      ring
    rw [e]
    exact lt_of_prune (m := 5) (by omega) (by omega) (by omega) (cs5 x3 x4 x5 x6 x7) h
  · exact lev4_sound ((allL_iff _ _).mp h x3 ((mem_rng (by omega)).mpr ⟨l3, u3⟩))
      x4 x5 x6 x7 l4 u4 l5 u5 l6 u6 l7 u7

/-- **The search below three fixed components is sound**: if `chk3 tab x0 x1 x2` succeeds, every
number `(x0, x1, x2, x3, …, x7)` with `|x_i| ≤ x0` has `T > 136`, or a norm other than `±1`, or
is in the table. -/
theorem chk3_sound {tab : List Entry} {x0 x1 x2 : ℤ} (h : chk3 tab x0 x1 x2 = true)
    (x3 x4 x5 x6 x7 : ℤ) (l3 : -x0 ≤ x3) (u3 : x3 ≤ x0) (l4 : -x0 ≤ x4) (u4 : x4 ≤ x0)
    (l5 : -x0 ≤ x5) (u5 : x5 ≤ x0) (l6 : -x0 ≤ x6) (u6 : x6 ≤ x0) (l7 : -x0 ≤ x7) (u7 : x7 ≤ x0) :
    leafOK tab ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ = true := by
  rw [chk3] at h
  exact lev3_sound h x3 x4 x5 x6 x7 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7

theorem chk3all_iff (tab : List Entry) (x0 x1 : ℤ) :
    ∀ l : List ℤ, chk3all tab x0 x1 l = true ↔ ∀ a ∈ l, chk3 tab x0 x1 a = true
  | [] => by simp only [chk3all, List.not_mem_nil, false_imp_iff, implies_true]
  | a :: l => by rw [chk3all, Bool.and_eq_true, chk3all_iff tab x0 x1 l, List.forall_mem_cons]

/-- What a successful run over a list of blocks says about each block. -/
theorem chk2all_mem : ∀ {l : List (ℤ × ℤ × List Entry)}, chk2all l = true →
    ∀ (x0 x1 : ℤ) (tab : List Entry), (x0, x1, tab) ∈ l →
      entriesOK tab = true ∧ chk3all tab x0 x1 (rng x0) = true
  | [], _, _, _, _, hm => absurd hm List.not_mem_nil
  | (y0, y1, t) :: l, h, x0, x1, tab, hm => by
    rw [chk2all, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with e | hm'
    · obtain ⟨rfl, rfl, rfl⟩ : x0 = y0 ∧ x1 = y1 ∧ tab = t := by
        simpa only [Prod.mk.injEq] using e
      exact h.1
    · exact chk2all_mem h.2 x0 x1 tab hm'

/-- The 24 blocks are all the pairs `(x0, x1)` with `1 ≤ x0 ≤ 4`, `|x1| ≤ x0` (a
computation). -/
theorem blocks_cover : ∀ x0 ∈ [(1 : ℤ), 2, 3, 4], ∀ x1 ∈ rng x0,
    (blocks.any fun b => b.1 == x0 && b.2.1 == x1) = true := by
  decide +kernel

theorem exists_block {x0 x1 : ℤ} (h1 : 1 ≤ x0) (h4 : x0 ≤ 4) (hl : -x0 ≤ x1) (hu : x1 ≤ x0) :
    ∃ tab, (x0, x1, tab) ∈ blocks := by
  have hx0 : x0 ∈ [(1 : ℤ), 2, 3, 4] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have h := blocks_cover x0 hx0 x1 ((mem_rng (by omega)).mpr ⟨hl, hu⟩)
  rw [List.any_eq_true] at h
  obtain ⟨⟨y0, y1, tab⟩, hm, hb⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨tab, hm⟩

/-! ### The numbers with `T ≤ 136` and norm `±1` -/

/-- The first component is bounded by the trace form (`T_lower` with one component fixed). -/
theorem seventeen_sq_x0_le (x : R8) : 17 * (x.x0 * x.x0) ≤ 3 * T x := by
  have h := T_lower (k1 := 3) (m := 7) (s := x.x0) (q := x.x0 * x.x0) (by omega)
    (by omega) (by omega) (cs7 x.x1 x.x2 x.x3 x.x4 x.x5 x.x6 x.x7)
  have e : T x = 17 * (x.x0 * x.x0 + (x.x1 * x.x1 + x.x2 * x.x2 + x.x3 * x.x3 + x.x4 * x.x4 +
      x.x5 * x.x5 + x.x6 * x.x6 + x.x7 * x.x7)) -
      2 * ((x.x0 + (x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7)) *
        (x.x0 + (x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7))) := by
    simp only [T]
    ring
  rw [e]
  linarith

/-- A number is *canonical* if its first component is the largest in absolute value and is not
negative. -/
def Canon (x : R8) : Prop :=
  (-x.x0 ≤ x.x1 ∧ x.x1 ≤ x.x0) ∧ (-x.x0 ≤ x.x2 ∧ x.x2 ≤ x.x0) ∧ (-x.x0 ≤ x.x3 ∧ x.x3 ≤ x.x0) ∧
    (-x.x0 ≤ x.x4 ∧ x.x4 ≤ x.x0) ∧ (-x.x0 ≤ x.x5 ∧ x.x5 ≤ x.x0) ∧ (-x.x0 ≤ x.x6 ∧ x.x6 ≤ x.x0) ∧
    (-x.x0 ≤ x.x7 ∧ x.x7 ≤ x.x0)

/-- **The list**: a canonical number with `T ≤ 136` and norm `±1` is in the table of its block,
and every line of that table is correct. -/
theorem hasX_of_canon {x : R8} (hc : Canon x) (h0 : x ≠ 0) (hT : T x ≤ 136)
    (hN : (Nm x).natAbs = 1) : ∃ tab, entriesOK tab = true ∧ hasX tab x = true := by
  have hsq := seventeen_sq_x0_le x
  rw [Nm_eq_nmf] at hN
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := x
  obtain ⟨⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l4, u4⟩, ⟨l5, u5⟩, ⟨l6, u6⟩, ⟨l7, u7⟩⟩ := hc
  simp only at l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 hsq
  have h1 : 1 ≤ x0 := by
    by_contra hlt
    apply h0
    ext <;> simp only [zero_x0, zero_x1, zero_x2, zero_x3, zero_x4, zero_x5, zero_x6, zero_x7] <;>
      omega
  have h4 : x0 ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ x0 := by omega
    nlinarith
  obtain ⟨tab, hm⟩ := exists_block h1 h4 l1 u1
  obtain ⟨hok, hall⟩ := chk2all_mem blocks_ok x0 x1 tab hm
  have h3 := (chk3all_iff tab x0 x1 _).mp hall x2 ((mem_rng (by omega)).mpr ⟨l2, u2⟩)
  have hleaf := chk3_sound h3 x3 x4 x5 x6 x7 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7
  refine ⟨tab, hok, ?_⟩
  rw [leafOK, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hleaf
  rcases hleaf with (h | h) | h
  · exact absurd h (not_lt.mpr hT)
  · exact absurd hN h
  · exact h

/-- A canonical number with `T ≤ 136` and norm `±1` is the value of a standard unit. -/
theorem good_of_canon {x : R8} (hc : Canon x) (h0 : x ≠ 0) (hT : T x ≤ 136)
    (hN : (Nm x).natAbs = 1) : Good x := by
  obtain ⟨tab, hok, hx⟩ := hasX_of_canon hc h0 hT hN
  obtain ⟨e, he, rfl⟩ := exists_mem_of_hasX hx
  exact exists_isStd_of_entryOK (entryOK_of_mem hok e he)

theorem exists_max_list : ∀ l : List ℕ, l ≠ [] → ∃ c ∈ l, ∀ b ∈ l, b ≤ c
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact le_rfl
      · exact absurd hb' List.not_mem_nil⟩
  | a :: b :: l, _ => by
    obtain ⟨c, hc, hmax⟩ := exists_max_list (b :: l) (List.cons_ne_nil _ _)
    rcases le_total a c with h | h
    · refine ⟨c, List.mem_cons_of_mem _ hc, fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact h
      · exact hmax d hd'
    · refine ⟨a, List.mem_cons_self, fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact le_rfl
      · exact (hmax d hd').trans h

theorem canon_aux {a b : ℤ} (h : a.natAbs ≤ b.natAbs) (hb : 0 ≤ b) : -b ≤ a ∧ a ≤ b := by
  omega

theorem canon_aux_neg {a b : ℤ} (h : a.natAbs ≤ b.natAbs) (hb : b ≤ 0) :
    -(-b) ≤ -a ∧ -a ≤ -b := by
  omega

/-- If the first component is the largest in absolute value, the number or its negative is
canonical. -/
theorem good_of_dominant (y : R8) (hT : T y ≤ 136) (hN : (Nm y).natAbs = 1)
    (hd : y.x1.natAbs ≤ y.x0.natAbs ∧ y.x2.natAbs ≤ y.x0.natAbs ∧ y.x3.natAbs ≤ y.x0.natAbs ∧
      y.x4.natAbs ≤ y.x0.natAbs ∧ y.x5.natAbs ≤ y.x0.natAbs ∧ y.x6.natAbs ≤ y.x0.natAbs ∧
      y.x7.natAbs ≤ y.x0.natAbs) : Good y := by
  have h0 : y ≠ 0 := by
    rintro rfl
    rw [Nm_zero] at hN
    exact absurd hN (by decide)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := hd
  rcases le_total 0 y.x0 with hs | hs
  · exact good_of_canon ⟨canon_aux d1 hs, canon_aux d2 hs, canon_aux d3 hs, canon_aux d4 hs,
      canon_aux d5 hs, canon_aux d6 hs, canon_aux d7 hs⟩ h0 hT hN
  · have hc : Canon (-y) := ⟨canon_aux_neg d1 hs, canon_aux_neg d2 hs, canon_aux_neg d3 hs,
      canon_aux_neg d4 hs, canon_aux_neg d5 hs, canon_aux_neg d6 hs, canon_aux_neg d7 hs⟩
    exact good_of_neg (good_of_canon hc (neg_ne_zero.mpr h0) (by rw [T_neg]; exact hT)
      (by rw [Nm_neg]; exact hN))

/-- **Every number with `T ≤ 136` and norm `±1` is the value of a standard unit.** Some
conjugate of it, or the negative of one, is canonical: bring a component of largest absolute
value to the front. -/
theorem good_of_small (x : R8) (hT : T x ≤ 136) (hN : (Nm x).natAbs = 1) : Good x := by
  obtain ⟨c, hc, hmax⟩ := exists_max_list [x.x0.natAbs, x.x1.natAbs, x.x2.natAbs, x.x3.natAbs,
    x.x4.natAbs, x.x5.natAbs, x.x6.natAbs, x.x7.natAbs] (List.cons_ne_nil _ _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hmax
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩ := hmax
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_of_dominant x hT hN ⟨m1, m2, m3, m4, m5, m6, m7⟩
  · have h : Good (sh (sh (sh (sh (sh (sh (sh x))))))) :=
      good_of_dominant _ (by simpa only [T_sh] using hT) (by simpa only [Nm_sh] using hN)
        ⟨m2, m3, m4, m5, m6, m7, m0⟩
    exact good_of_sh (good_of_sh (good_of_sh (good_of_sh (good_of_sh (good_of_sh (good_of_sh h))))))
  · have h : Good (sh (sh (sh (sh (sh (sh x)))))) :=
      good_of_dominant _ (by simpa only [T_sh] using hT) (by simpa only [Nm_sh] using hN)
        ⟨m3, m4, m5, m6, m7, m0, m1⟩
    exact good_of_sh (good_of_sh (good_of_sh (good_of_sh (good_of_sh (good_of_sh h)))))
  · have h : Good (sh (sh (sh (sh (sh x))))) :=
      good_of_dominant _ (by simpa only [T_sh] using hT) (by simpa only [Nm_sh] using hN)
        ⟨m4, m5, m6, m7, m0, m1, m2⟩
    exact good_of_sh (good_of_sh (good_of_sh (good_of_sh (good_of_sh h))))
  · have h : Good (sh (sh (sh (sh x)))) :=
      good_of_dominant _ (by simpa only [T_sh] using hT) (by simpa only [Nm_sh] using hN)
        ⟨m5, m6, m7, m0, m1, m2, m3⟩
    exact good_of_sh (good_of_sh (good_of_sh (good_of_sh h)))
  · have h : Good (sh (sh (sh x))) :=
      good_of_dominant _ (by simpa only [T_sh] using hT) (by simpa only [Nm_sh] using hN)
        ⟨m6, m7, m0, m1, m2, m3, m4⟩
    exact good_of_sh (good_of_sh (good_of_sh h))
  · have h : Good (sh (sh x)) :=
      good_of_dominant _ (by simpa only [T_sh] using hT) (by simpa only [Nm_sh] using hN)
        ⟨m7, m0, m1, m2, m3, m4, m5⟩
    exact good_of_sh (good_of_sh h)
  · have h : Good (sh x) :=
      good_of_dominant _ (by simpa only [T_sh] using hT) (by simpa only [Nm_sh] using hN)
        ⟨m0, m1, m2, m3, m4, m5, m6⟩
    exact good_of_sh h

/-- A unit with `T ≤ 136` is standard. -/
theorem isStd_of_small {u : R8ˣ} (h : T (u : R8) ≤ 136) : IsStd u := by
  have hN : (Nm (u : R8)).natAbs = 1 := by
    rcases (isUnit_iff_Nm _).mp u.isUnit with h1 | h1 <;> rw [h1] <;> rfl
  obtain ⟨w, hw, hx⟩ := good_of_small _ h hN
  have e : w = u := Units.ext hx
  rw [← e]
  exact hw

/-! ### All units -/

/-- The induction: units with `T ≤ n`. -/
theorem isStd_aux (n : ℕ) : ∀ u : R8ˣ, T (u : R8) ≤ n → IsStd u := by
  induction n with
  | zero =>
    intro u h
    exact isStd_of_small (h.trans (by omega))
  | succ n ih =>
    intro u h
    push_cast at h
    by_cases hr : ∃ t ∈ redTab, T ((u : R8) * t.x) < T (u : R8)
    · obtain ⟨t, ht, hlt⟩ := hr
      obtain ⟨w, hw, hx⟩ := exists_isStd_of_entryOK (entryOK_of_mem redTab_ok t ht)
      have hv : ((u * w : R8ˣ) : R8) = (u : R8) * t.x := by rw [Units.val_mul, hx]
      have h' : IsStd (u * w) := ih _ (by rw [hv]; omega)
      have e : u = u * w * w⁻¹ := (mul_inv_cancel_right u _).symm
      rw [e]
      exact isStd_mul h' (isStd_inv hw)
    · have hr' : ∀ t ∈ redTab, T (u : R8) ≤ T ((u : R8) * t.x) := fun t ht =>
        not_lt.mp fun hlt => hr ⟨t, ht, hlt⟩
      rcases small_or_small u.mul_inv hr' with hs | hs
      · exact isStd_of_small hs
      · have h3 := isStd_inv (isStd_of_small (u := u⁻¹) hs)
        rwa [inv_inv] at h3

/-- **Every number with an inverse is
`± η₂^a₂ · η₃^a₃ · η₄^a₄ · η₅^a₅ · η₆^a₆ · η₇^a₇ · η₈^a₈`.** -/
theorem unit_eq (u : R8ˣ) : IsStd u :=
  isStd_aux (T (u : R8)).toNat u (by have := T_nonneg (u : R8); omega)

end Fermat.Seventeen.Eight

#print axioms Fermat.Seventeen.Eight.unit_eq
