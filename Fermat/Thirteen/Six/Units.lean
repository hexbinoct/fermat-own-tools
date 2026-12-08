import Fermat.Thirteen.Six.Basic

/-!
# The units of the numbers with six components

The numbers are the sextuples of integers of `Fermat/Thirteen/Six/Basic.lean`
(`(x0, …, x5) = x0·t₁ + x1·t₂ + x2·t₄ + x3·t₅ + x4·t₃ + x5·t₆`, with `1 = (−1, …, −1)`).
Everything in this file is built from whole numbers only: `ℤ`, `ℕ`, the sextuples, and the group
of sextuples that have an inverse. No real numbers, no number fields, no polynomials, no
logarithms.

## What is proved

**`unit_eq`: every number with an inverse is `± η₂^a · η₃^b · η₄^c · η₅^d · η₆^e`** with integers
`a, …, e`, where

    η₂ = t₁,  η₃ = 1 + t₂,  η₄ = t₁ + t₃,  η₅ = 1 + t₂ + t₄,  η₆ = t₁ + t₃ + t₅

(the classical "circular" units: in the usual reading,
`η_k = (ζ^k − ζ^(−k)) / (ζ − ζ⁻¹) = ζ^(k−1) + ζ^(k−3) + … + ζ^(−(k−1))`).

This is classical: in the usual language it says that the circular units are all the units of
the real field of the 13th roots of unity, which is Dirichlet's unit theorem together with the
fact that the class number of that field is one. Neither is used: the proof below is a finite
computation, of the same shape as the one for three components at 7
(`Fermat/Seven/Triple/Units.lean`).

## How

**The reduction identity** (`reduction_identity`). There are five units `s₁, …, s₅`, a unit `v`
(the multiplier) and whole numbers `k₁, …, k₅`, `c₀`, `A₁, …, A₄`, `M`, all positive, such that
for all sextuples `u`, `y`, writing `σ` for the conjugation `sh`,

    c₀·T(u)·T(y) + Σ_i k_i · Σ_j [T(u·σ^j s_i) − T(u)]·T(σ^j v·y) + Σ_d A_d·T(u·σ^d y)
        = M·T(u·y),

with `i = 1..5`, `j = 0..5`, `d = 1..4`. It is an identity between integer polynomials in the
twelve components. The reason it holds: `T(x)` is the sum of the six conjugates of `x²`, so for
any `s` and `v`

    Σ_j [T(u·σ^j s) − T(u)]·T(σ^j v·y) = Σ_d [T(s·σ^d v) − T(v)]·T(u·σ^d y)

(`red_generic`: both sides, written out with the conjugates of `u²`, `s²`, `v²`, `y²`, are the
same sum of products; `red_aux1` … `red_aux5` are the five cases, with the six whole numbers
on the right computed), and `T(u)·T(y) = Σ_d T(u·σ^d y)` (`T_mul_T`). After that the identity is
linear arithmetic: the weights `k_i` make the coefficient of `T(u·σ^d y)` equal to `−c₀ − A_d`
with `A_d ≥ 0` for `d ≠ 0`. The units `s_i`, `v` and the weights were found by a linear
programme (`experiments/path_w_units_lp.py`) and made exact, in whole numbers, by
`experiments/path_w_units_cert.py`, which also prints the tables of this file.

**Reduced units are small** (`T_mul_T_le`, `small_or_small`). If `u·w = 1` and none of the 30
units `σ^j s_i` lowers `T(u)`, every term on the left with `y = w` is `≥ 0`, and `T(1) = 6`, so
`c₀·T(u)·T(w) ≤ 6M`, that is `T(u)·T(w) ≤ 1279 < 36²`: one of `T(u)`, `T(w)` is at most 35.

**The list** (`small_mem`). `13·x_i² ≤ 3·T(x)` for each component (`thirteen_sq_x0_le`), so
`T(x) ≤ 35` leaves the 15,625 sextuples with components between `−2` and `2`. A finite check
(`box_check`, by kernel computation) finds among them 342 nonzero ones with `T ≤ 35`: 234 that
are in the table `table`, and 108 whose norm is not `±1`. Each line of the table is a sextuple
together with a sign and five exponents, and `table_ok` checks, again by computation, that the
sextuple is that signed product of powers of the `η_k`.

**All units** (`unit_eq`). Induction on `T(u)`: if one of the 30 reducing units lowers `T`,
multiply by it (they are products of the `η_k` as well: `redTable`, `redTable_ok`) and use the
induction hypothesis; otherwise `u` or `u⁻¹` is on the list.
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Thirteen.Six

/-! ### The reduction identity -/

/-- `T (u * s)` under a name of its own. The proofs by linear arithmetic below work with some
seventy numbers of this shape, and must tell them apart without unfolding the rule of
multiplication. -/
def TM (u s : R6) : ℤ := T (u * s)

theorem T_mul_eq (u s : R6) : T (u * s) = TM u s := rfl

/-- The product of two values of the trace form: `T u · T y = Σ_d T (u · σ^d y)`. Both sides are
sums of the 36 products of a conjugate of `u²` with a conjugate of `y²` (`tr_sq`). -/
theorem T_mul_T (u y : R6) :
    T u * T y = T (u * y) + T (u * sh y) + T (u * sh (sh y)) + T (u * sh (sh (sh y))) +
      T (u * sh (sh (sh (sh y)))) + T (u * sh (sh (sh (sh (sh y))))) := by
  apply intCast_injective
  simp only [Int.cast_add, Int.cast_mul, ← tr_sq, map_mul, sh_six]
  ring

/-- Moving the conjugations from one pair to the other:
`Σ_j T (u · σ^j s) · T (σ^j v · y) = Σ_d T (s · σ^d v) · T (u · σ^d y)`. Both sides are the sum of
the 216 products `σ^k u² · σ^(k+j) s² · σ^(l+j) v² · σ^l y²` (`tr_sq`). -/
theorem T_shift_sum (u s v y : R6) :
    T (u * s) * T (v * y) + T (u * sh s) * T (sh v * y) +
        T (u * sh (sh s)) * T (sh (sh v) * y) +
        T (u * sh (sh (sh s))) * T (sh (sh (sh v)) * y) +
        T (u * sh (sh (sh (sh s)))) * T (sh (sh (sh (sh v))) * y) +
        T (u * sh (sh (sh (sh (sh s))))) * T (sh (sh (sh (sh (sh v)))) * y) =
      T (s * v) * T (u * y) + T (s * sh v) * T (u * sh y) +
        T (s * sh (sh v)) * T (u * sh (sh y)) +
        T (s * sh (sh (sh v))) * T (u * sh (sh (sh y))) +
        T (s * sh (sh (sh (sh v)))) * T (u * sh (sh (sh (sh y)))) +
        T (s * sh (sh (sh (sh (sh v))))) * T (u * sh (sh (sh (sh (sh y))))) := by
  apply intCast_injective
  simp only [Int.cast_add, Int.cast_mul, ← tr_sq, map_mul, sh_six]
  ring

/-- **One reducing unit against the multiplier.** For any `s` and `v`, with conjugates
`s_j = σ^j s`, `v_j = σ^j v` and the whole numbers `d_k = T (s · σ^k v) − T v`:

    Σ_j [T (u · s_j) − T u] · T (v_j · y) = Σ_k d_k · T (u · σ^k y).

The conjugates and the six numbers are parameters, so that for explicit `s` and `v` the three
hypotheses are closed statements, checked by computation. -/
theorem red_generic {s0 s1 s2 s3 s4 s5 v0 v1 v2 v3 v4 v5 : R6} {d0 d1 d2 d3 d4 d5 : ℤ}
    (hs : s1 = sh s0 ∧ s2 = sh s1 ∧ s3 = sh s2 ∧ s4 = sh s3 ∧ s5 = sh s4)
    (hv : v1 = sh v0 ∧ v2 = sh v1 ∧ v3 = sh v2 ∧ v4 = sh v3 ∧ v5 = sh v4)
    (hd : T (s0 * v0) - T v0 = d0 ∧ T (s0 * v1) - T v0 = d1 ∧ T (s0 * v2) - T v0 = d2 ∧
      T (s0 * v3) - T v0 = d3 ∧ T (s0 * v4) - T v0 = d4 ∧ T (s0 * v5) - T v0 = d5) (u y : R6) :
    (T (u * s0) - T u) * T (v0 * y) + (T (u * s1) - T u) * T (v1 * y) +
        (T (u * s2) - T u) * T (v2 * y) + (T (u * s3) - T u) * T (v3 * y) +
        (T (u * s4) - T u) * T (v4 * y) + (T (u * s5) - T u) * T (v5 * y) =
      d0 * T (u * y) + d1 * T (u * sh y) + d2 * T (u * sh (sh y)) +
        d3 * T (u * sh (sh (sh y))) + d4 * T (u * sh (sh (sh (sh y)))) +
        d5 * T (u * sh (sh (sh (sh (sh y))))) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hv
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hd
  have h1 := T_shift_sum u s0 v0 y
  have h2 := T_mul_T y v0
  have h3 := T_mul_T u y
  simp only [mul_comm y] at h2
  simp only [T_mul_eq] at h1 h2 h3 ⊢
  linear_combination h1 + T u * h2 - T v0 * h3

/-- The first reducing unit `s1 = ⟨1, 2, 0, 0, 1, 2⟩` and its conjugates, against the
conjugates of the multiplier: the coefficients on the right are `T (s1 * sh^d v) - T v`,
`d = 0, …, 5`. -/
theorem red_aux1 (u y : R6) :
    (T (u * ⟨1, 2, 0, 0, 1, 2⟩) - T u) * T (⟨-7, -16, -1, -4, -11, -14⟩ * y) +
      (T (u * ⟨2, 1, 2, 0, 0, 1⟩) - T u) * T (⟨-14, -7, -16, -1, -4, -11⟩ * y) +
      (T (u * ⟨1, 2, 1, 2, 0, 0⟩) - T u) * T (⟨-11, -14, -7, -16, -1, -4⟩ * y) +
      (T (u * ⟨0, 1, 2, 1, 2, 0⟩) - T u) * T (⟨-4, -11, -14, -7, -16, -1⟩ * y) +
      (T (u * ⟨0, 0, 1, 2, 1, 2⟩) - T u) * T (⟨-1, -4, -11, -14, -7, -16⟩ * y) +
      (T (u * ⟨2, 0, 0, 1, 2, 1⟩) - T u) * T (⟨-16, -1, -4, -11, -14, -7⟩ * y) =
      142259 * T (u * y) +
      1833 * T (u * sh y) +
      (-2353) * T (u * sh (sh y)) +
      1989 * T (u * sh (sh (sh y))) +
      (-2197) * T (u * sh (sh (sh (sh y)))) +
      (-1703) * T (u * sh (sh (sh (sh (sh y))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The second reducing unit `s2 = ⟨0, -1, 0, 0, -1, -1⟩` and its conjugates, against the
conjugates of the multiplier: the coefficients on the right are `T (s2 * sh^d v) - T v`,
`d = 0, …, 5`. -/
theorem red_aux2 (u y : R6) :
    (T (u * ⟨0, -1, 0, 0, -1, -1⟩) - T u) * T (⟨-7, -16, -1, -4, -11, -14⟩ * y) +
      (T (u * ⟨-1, 0, -1, 0, 0, -1⟩) - T u) * T (⟨-14, -7, -16, -1, -4, -11⟩ * y) +
      (T (u * ⟨-1, -1, 0, -1, 0, 0⟩) - T u) * T (⟨-11, -14, -7, -16, -1, -4⟩ * y) +
      (T (u * ⟨0, -1, -1, 0, -1, 0⟩) - T u) * T (⟨-4, -11, -14, -7, -16, -1⟩ * y) +
      (T (u * ⟨0, 0, -1, -1, 0, -1⟩) - T u) * T (⟨-1, -4, -11, -14, -7, -16⟩ * y) +
      (T (u * ⟨-1, 0, 0, -1, -1, 0⟩) - T u) * T (⟨-16, -1, -4, -11, -14, -7⟩ * y) =
      43532 * T (u * y) +
      (-1487) * T (u * sh y) +
      2660 * T (u * sh (sh y)) +
      (-603) * T (u * sh (sh (sh y))) +
      (-1812) * T (u * sh (sh (sh (sh y)))) +
      (-1955) * T (u * sh (sh (sh (sh (sh y))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The third reducing unit `s3 = ⟨-1, -2, -1, -1, -2, -2⟩` and its conjugates, against the
conjugates of the multiplier: the coefficients on the right are `T (s3 * sh^d v) - T v`,
`d = 0, …, 5`. -/
theorem red_aux3 (u y : R6) :
    (T (u * ⟨-1, -2, -1, -1, -2, -2⟩) - T u) * T (⟨-7, -16, -1, -4, -11, -14⟩ * y) +
      (T (u * ⟨-2, -1, -2, -1, -1, -2⟩) - T u) * T (⟨-14, -7, -16, -1, -4, -11⟩ * y) +
      (T (u * ⟨-2, -2, -1, -2, -1, -1⟩) - T u) * T (⟨-11, -14, -7, -16, -1, -4⟩ * y) +
      (T (u * ⟨-1, -2, -2, -1, -2, -1⟩) - T u) * T (⟨-4, -11, -14, -7, -16, -1⟩ * y) +
      (T (u * ⟨-1, -1, -2, -2, -1, -2⟩) - T u) * T (⟨-1, -4, -11, -14, -7, -16⟩ * y) +
      (T (u * ⟨-2, -1, -1, -2, -2, -1⟩) - T u) * T (⟨-16, -1, -4, -11, -14, -7⟩ * y) =
      68501 * T (u * y) +
      (-2388) * T (u * sh y) +
      (-2219) * T (u * sh (sh y)) +
      6816 * T (u * sh (sh (sh y))) +
      3917 * T (u * sh (sh (sh (sh y)))) +
      (-2024) * T (u * sh (sh (sh (sh (sh y))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The fourth reducing unit `s4 = ⟨1, 2, 0, 0, 1, 1⟩` and its conjugates, against the
conjugates of the multiplier: the coefficients on the right are `T (s4 * sh^d v) - T v`,
`d = 0, …, 5`. -/
theorem red_aux4 (u y : R6) :
    (T (u * ⟨1, 2, 0, 0, 1, 1⟩) - T u) * T (⟨-7, -16, -1, -4, -11, -14⟩ * y) +
      (T (u * ⟨1, 1, 2, 0, 0, 1⟩) - T u) * T (⟨-14, -7, -16, -1, -4, -11⟩ * y) +
      (T (u * ⟨1, 1, 1, 2, 0, 0⟩) - T u) * T (⟨-11, -14, -7, -16, -1, -4⟩ * y) +
      (T (u * ⟨0, 1, 1, 1, 2, 0⟩) - T u) * T (⟨-4, -11, -14, -7, -16, -1⟩ * y) +
      (T (u * ⟨0, 0, 1, 1, 1, 2⟩) - T u) * T (⟨-1, -4, -11, -14, -7, -16⟩ * y) +
      (T (u * ⟨2, 0, 0, 1, 1, 1⟩) - T u) * T (⟨-16, -1, -4, -11, -14, -7⟩ * y) =
      89203 * T (u * y) +
      (-1758) * T (u * sh y) +
      (-965) * T (u * sh (sh y)) +
      (-2122) * T (u * sh (sh (sh y))) +
      12087 * T (u * sh (sh (sh (sh y)))) +
      (-2330) * T (u * sh (sh (sh (sh (sh y))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The fifth reducing unit `s5 = ⟨1, 1, 0, 0, 1, 1⟩` and its conjugates, against the
conjugates of the multiplier: the coefficients on the right are `T (s5 * sh^d v) - T v`,
`d = 0, …, 5`. -/
theorem red_aux5 (u y : R6) :
    (T (u * ⟨1, 1, 0, 0, 1, 1⟩) - T u) * T (⟨-7, -16, -1, -4, -11, -14⟩ * y) +
      (T (u * ⟨1, 1, 1, 0, 0, 1⟩) - T u) * T (⟨-14, -7, -16, -1, -4, -11⟩ * y) +
      (T (u * ⟨1, 1, 1, 1, 0, 0⟩) - T u) * T (⟨-11, -14, -7, -16, -1, -4⟩ * y) +
      (T (u * ⟨0, 1, 1, 1, 1, 0⟩) - T u) * T (⟨-4, -11, -14, -7, -16, -1⟩ * y) +
      (T (u * ⟨0, 0, 1, 1, 1, 1⟩) - T u) * T (⟨-1, -4, -11, -14, -7, -16⟩ * y) +
      (T (u * ⟨1, 0, 0, 1, 1, 1⟩) - T u) * T (⟨-16, -1, -4, -11, -14, -7⟩ * y) =
      38315 * T (u * y) +
      (-841) * T (u * sh y) +
      (-1361) * T (u * sh (sh y)) +
      (-2505) * T (u * sh (sh (sh y))) +
      1239 * T (u * sh (sh (sh (sh y)))) +
      2799 * T (u * sh (sh (sh (sh (sh y))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- **The reduction identity**, with multiplier `81859076`: an identity between integer
polynomials in the twelve components of `u` and `y`. The 30 sextuples multiplied with `u` are
the five reducing units and their conjugates (`redTable_shifts`); the six sextuples multiplied
with `y` are the conjugates of the multiplier `v = (−7, −16, −1, −4, −11, −14)`. -/
theorem reduction_identity (u y : R6) :
    383958 * (T u * T y) +
      326 * ((T (u * ⟨1, 2, 0, 0, 1, 2⟩) - T u) * T (⟨-7, -16, -1, -4, -11, -14⟩ * y) +
        (T (u * ⟨2, 1, 2, 0, 0, 1⟩) - T u) * T (⟨-14, -7, -16, -1, -4, -11⟩ * y) +
        (T (u * ⟨1, 2, 1, 2, 0, 0⟩) - T u) * T (⟨-11, -14, -7, -16, -1, -4⟩ * y) +
        (T (u * ⟨0, 1, 2, 1, 2, 0⟩) - T u) * T (⟨-4, -11, -14, -7, -16, -1⟩ * y) +
        (T (u * ⟨0, 0, 1, 2, 1, 2⟩) - T u) * T (⟨-1, -4, -11, -14, -7, -16⟩ * y) +
        (T (u * ⟨2, 0, 0, 1, 2, 1⟩) - T u) * T (⟨-16, -1, -4, -11, -14, -7⟩ * y)) +
      367 * ((T (u * ⟨0, -1, 0, 0, -1, -1⟩) - T u) * T (⟨-7, -16, -1, -4, -11, -14⟩ * y) +
        (T (u * ⟨-1, 0, -1, 0, 0, -1⟩) - T u) * T (⟨-14, -7, -16, -1, -4, -11⟩ * y) +
        (T (u * ⟨-1, -1, 0, -1, 0, 0⟩) - T u) * T (⟨-11, -14, -7, -16, -1, -4⟩ * y) +
        (T (u * ⟨0, -1, -1, 0, -1, 0⟩) - T u) * T (⟨-4, -11, -14, -7, -16, -1⟩ * y) +
        (T (u * ⟨0, 0, -1, -1, 0, -1⟩) - T u) * T (⟨-1, -4, -11, -14, -7, -16⟩ * y) +
        (T (u * ⟨-1, 0, 0, -1, -1, 0⟩) - T u) * T (⟨-16, -1, -4, -11, -14, -7⟩ * y)) +
      27 * ((T (u * ⟨-1, -2, -1, -1, -2, -2⟩) - T u) * T (⟨-7, -16, -1, -4, -11, -14⟩ * y) +
        (T (u * ⟨-2, -1, -2, -1, -1, -2⟩) - T u) * T (⟨-14, -7, -16, -1, -4, -11⟩ * y) +
        (T (u * ⟨-2, -2, -1, -2, -1, -1⟩) - T u) * T (⟨-11, -14, -7, -16, -1, -4⟩ * y) +
        (T (u * ⟨-1, -2, -2, -1, -2, -1⟩) - T u) * T (⟨-4, -11, -14, -7, -16, -1⟩ * y) +
        (T (u * ⟨-1, -1, -2, -2, -1, -2⟩) - T u) * T (⟨-1, -4, -11, -14, -7, -16⟩ * y) +
        (T (u * ⟨-2, -1, -1, -2, -2, -1⟩) - T u) * T (⟨-16, -1, -4, -11, -14, -7⟩ * y)) +
      36 * ((T (u * ⟨1, 2, 0, 0, 1, 1⟩) - T u) * T (⟨-7, -16, -1, -4, -11, -14⟩ * y) +
        (T (u * ⟨1, 1, 2, 0, 0, 1⟩) - T u) * T (⟨-14, -7, -16, -1, -4, -11⟩ * y) +
        (T (u * ⟨1, 1, 1, 2, 0, 0⟩) - T u) * T (⟨-11, -14, -7, -16, -1, -4⟩ * y) +
        (T (u * ⟨0, 1, 1, 1, 2, 0⟩) - T u) * T (⟨-4, -11, -14, -7, -16, -1⟩ * y) +
        (T (u * ⟨0, 0, 1, 1, 1, 2⟩) - T u) * T (⟨-1, -4, -11, -14, -7, -16⟩ * y) +
        (T (u * ⟨2, 0, 0, 1, 1, 1⟩) - T u) * T (⟨-16, -1, -4, -11, -14, -7⟩ * y)) +
      367 * ((T (u * ⟨1, 1, 0, 0, 1, 1⟩) - T u) * T (⟨-7, -16, -1, -4, -11, -14⟩ * y) +
        (T (u * ⟨1, 1, 1, 0, 0, 1⟩) - T u) * T (⟨-14, -7, -16, -1, -4, -11⟩ * y) +
        (T (u * ⟨1, 1, 1, 1, 0, 0⟩) - T u) * T (⟨-11, -14, -7, -16, -1, -4⟩ * y) +
        (T (u * ⟨0, 1, 1, 1, 1, 0⟩) - T u) * T (⟨-4, -11, -14, -7, -16, -1⟩ * y) +
        (T (u * ⟨0, 0, 1, 1, 1, 1⟩) - T u) * T (⟨-1, -4, -11, -14, -7, -16⟩ * y) +
        (T (u * ⟨1, 0, 0, 1, 1, 1⟩) - T u) * T (⟨-16, -1, -4, -11, -14, -7⟩ * y)) +
      624 * T (u * sh y) + 1040 * T (u * sh (sh y)) + 624 * T (u * sh (sh (sh y))) +
      1664 * T (u * sh (sh (sh (sh y)))) =
      81859076 * T (u * y) := by
  have h0 := T_mul_T u y
  have h1 := red_aux1 u y
  have h2 := red_aux2 u y
  have h3 := red_aux3 u y
  have h4 := red_aux4 u y
  have h5 := red_aux5 u y
  simp only [T_mul_eq] at h0 h1 h2 h3 h4 h5 ⊢
  linear_combination 383958 * h0 + 326 * h1 + 367 * h2 + 27 * h3 + 36 * h4 + 367 * h5

/-! ### The five units and the words in them -/

/-- `η₂ = t₁`. -/
def η2 : R6 := ⟨1, 0, 0, 0, 0, 0⟩
/-- `η₃ = 1 + t₂`. -/
def η3 : R6 := ⟨-1, 0, -1, -1, -1, -1⟩
/-- `η₄ = t₁ + t₃`. -/
def η4 : R6 := ⟨1, 0, 0, 0, 1, 0⟩
/-- `η₅ = 1 + t₂ + t₄`. -/
def η5 : R6 := ⟨-1, 0, 0, -1, -1, -1⟩
/-- `η₆ = t₁ + t₃ + t₅`. -/
def η6 : R6 := ⟨1, 0, 0, 1, 1, 0⟩
/-- The inverse of `η₂`. -/
def η2i : R6 := ⟨0, -1, 0, 0, -1, -1⟩
/-- The inverse of `η₃`. -/
def η3i : R6 := ⟨0, 0, -1, 0, -1, 0⟩
/-- The inverse of `η₄`. -/
def η4i : R6 := ⟨1, 1, 1, 0, 1, 1⟩
/-- The inverse of `η₅`. -/
def η5i : R6 := ⟨1, 1, 1, 1, 0, 0⟩
/-- The inverse of `η₆`. -/
def η6i : R6 := ⟨0, 0, 0, 0, 0, -1⟩

theorem η2_eq : η2 = t1 := by decide
theorem η3_eq : η3 = 1 + t2 := by decide
theorem η4_eq : η4 = t1 + t3 := by decide
theorem η5_eq : η5 = 1 + t2 + t4 := by decide
theorem η6_eq : η6 = t1 + t3 + t5 := by decide

/-- The unit `η₂`. -/
def H2 : R6ˣ := ⟨η2, η2i, by decide, by decide⟩
/-- The unit `η₃`. -/
def H3 : R6ˣ := ⟨η3, η3i, by decide, by decide⟩
/-- The unit `η₄`. -/
def H4 : R6ˣ := ⟨η4, η4i, by decide, by decide⟩
/-- The unit `η₅`. -/
def H5 : R6ˣ := ⟨η5, η5i, by decide, by decide⟩
/-- The unit `η₆`. -/
def H6 : R6ˣ := ⟨η6, η6i, by decide, by decide⟩

@[simp] theorem val_H2 : (H2 : R6) = η2 := rfl
@[simp] theorem val_H3 : (H3 : R6) = η3 := rfl
@[simp] theorem val_H4 : (H4 : R6) = η4 := rfl
@[simp] theorem val_H5 : (H5 : R6) = η5 := rfl
@[simp] theorem val_H6 : (H6 : R6) = η6 := rfl
theorem val_H2_inv : ((H2⁻¹ : R6ˣ) : R6) = η2i := rfl
theorem val_H3_inv : ((H3⁻¹ : R6ˣ) : R6) = η3i := rfl
theorem val_H4_inv : ((H4⁻¹ : R6ˣ) : R6) = η4i := rfl
theorem val_H5_inv : ((H5⁻¹ : R6ˣ) : R6) = η5i := rfl
theorem val_H6_inv : ((H6⁻¹ : R6ˣ) : R6) = η6i := rfl

/-- A unit of the form `± η₂^a · η₃^b · η₄^c · η₅^d · η₆^e`. -/
def IsStd (u : R6ˣ) : Prop :=
  ∃ (ε : R6ˣ) (a b c d e : ℤ),
    (ε = 1 ∨ ε = -1) ∧ u = ε * H2 ^ a * H3 ^ b * H4 ^ c * H5 ^ d * H6 ^ e

theorem isStd_one : IsStd 1 := ⟨1, 0, 0, 0, 0, 0, Or.inl rfl, by simp⟩

theorem isStd_neg_one : IsStd (-1) := ⟨-1, 0, 0, 0, 0, 0, Or.inr rfl, by simp⟩

theorem sign_mul_sign {ε ε' : R6ˣ} (h : ε = 1 ∨ ε = -1) (h' : ε' = 1 ∨ ε' = -1) :
    ε * ε' = 1 ∨ ε * ε' = -1 := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

/-- Multiplying two words, in any commutative group. -/
theorem word_mul_word {G : Type*} [CommGroup G] (ε ε' g2 g3 g4 g5 g6 : G)
    (a b c d e a' b' c' d' e' : ℤ) :
    ε * g2 ^ a * g3 ^ b * g4 ^ c * g5 ^ d * g6 ^ e *
        (ε' * g2 ^ a' * g3 ^ b' * g4 ^ c' * g5 ^ d' * g6 ^ e') =
      ε * ε' * g2 ^ (a + a') * g3 ^ (b + b') * g4 ^ (c + c') * g5 ^ (d + d') * g6 ^ (e + e') := by
  simp only [zpow_add]
  ac_rfl

/-- The inverse of a word, in any commutative group. -/
theorem word_inv {G : Type*} [CommGroup G] (ε g2 g3 g4 g5 g6 : G) (a b c d e : ℤ) :
    (ε * g2 ^ a * g3 ^ b * g4 ^ c * g5 ^ d * g6 ^ e)⁻¹ =
      ε⁻¹ * g2 ^ (-a) * g3 ^ (-b) * g4 ^ (-c) * g5 ^ (-d) * g6 ^ (-e) := by
  simp only [mul_inv, zpow_neg]

theorem isStd_mul {u v : R6ˣ} (hu : IsStd u) (hv : IsStd v) : IsStd (u * v) := by
  obtain ⟨ε, a, b, c, d, e, hε, hu⟩ := hu
  obtain ⟨ε', a', b', c', d', e', hε', hv⟩ := hv
  refine ⟨ε * ε', a + a', b + b', c + c', d + d', e + e', sign_mul_sign hε hε', ?_⟩
  rw [hu, hv, word_mul_word]

theorem isStd_inv {u : R6ˣ} (hu : IsStd u) : IsStd u⁻¹ := by
  obtain ⟨ε, a, b, c, d, e, hε, rfl⟩ := hu
  have hεε : ε⁻¹ = ε := by
    rcases hε with rfl | rfl <;> simp
  refine ⟨ε, -a, -b, -c, -d, -e, hε, ?_⟩
  rw [word_inv, hεε]

theorem isStd_neg {u : R6ˣ} (hu : IsStd u) : IsStd (-u) := by
  have h := isStd_mul isStd_neg_one hu
  rwa [neg_one_mul] at h

/-- The word with sign `−1` (if `neg`) or `1` and the five exponents, as a unit. -/
def stdUnit (neg : Bool) (a b c d e : ℤ) : R6ˣ :=
  (if neg then -1 else 1) * H2 ^ a * H3 ^ b * H4 ^ c * H5 ^ d * H6 ^ e

theorem isStd_stdUnit (neg : Bool) (a b c d e : ℤ) : IsStd (stdUnit neg a b c d e) :=
  ⟨if neg then -1 else 1, a, b, c, d, e, by cases neg <;> simp, rfl⟩

/-- The power `g^n` with an integer exponent, computed from `g` and its inverse `gi`. -/
def ipow (g gi : R6) (n : ℤ) : R6 := if 0 ≤ n then g ^ n.toNat else gi ^ (-n).toNat

/-- The same word as a sextuple, in a form that can be computed. -/
def word (neg : Bool) (a b c d e : ℤ) : R6 :=
  (if neg then -1 else 1) * ipow η2 η2i a * ipow η3 η3i b * ipow η4 η4i c * ipow η5 η5i d *
    ipow η6 η6i e

theorem val_zpow (g : R6ˣ) (n : ℤ) :
    ((g ^ n : R6ˣ) : R6) = ipow (g : R6) ((g⁻¹ : R6ˣ) : R6) n := by
  unfold ipow
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Int.toNat_natCast]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, neg_neg, Int.toNat_natCast]

theorem val_stdUnit (neg : Bool) (a b c d e : ℤ) :
    ((stdUnit neg a b c d e : R6ˣ) : R6) = word neg a b c d e := by
  have hs : (((if neg then -1 else 1 : R6ˣ) : R6ˣ) : R6) = if neg then -1 else 1 := by
    cases neg <;> simp
  simp only [stdUnit, word, Units.val_mul, val_zpow, hs, val_H2, val_H3, val_H4, val_H5, val_H6,
    val_H2_inv, val_H3_inv, val_H4_inv, val_H5_inv, val_H6_inv]

/-! ### The tables -/

/-- A line of a table: a sextuple `x`, a sign (`neg` for `−1`) and five exponents, meaning
`x = ± η₂^a · η₃^b · η₄^c · η₅^d · η₆^e`. -/
structure Entry where
  /-- the sextuple -/
  x : R6
  /-- whether the sign is `−1` -/
  neg : Bool
  /-- the exponent of `η₂` -/
  a : ℤ
  /-- the exponent of `η₃` -/
  b : ℤ
  /-- the exponent of `η₄` -/
  c : ℤ
  /-- the exponent of `η₅` -/
  d : ℤ
  /-- the exponent of `η₆` -/
  e : ℤ

/-- The 30 reducing units: the five units `s₁, …, s₅` (entries 1, 7, 13, 19, 25) and their
conjugates, as words in the `η_k`. Printed by `experiments/path_w_units_cert.py --table`. -/
def redTable : List Entry := [
  ⟨⟨1, 2, 0, 0, 1, 2⟩, false, -1, 0, -1, 1, 0⟩, ⟨⟨2, 1, 2, 0, 0, 1⟩, false, 1, 1, -1, -1, 0⟩,
  ⟨⟨1, 2, 1, 2, 0, 0⟩, false, 0, -1, 1, -1, 1⟩, ⟨⟨0, 1, 2, 1, 2, 0⟩, true, 0, -1, 0, 1, -1⟩,
  ⟨⟨0, 0, 1, 2, 1, 2⟩, true, 1, 1, 0, 0, -1⟩, ⟨⟨2, 0, 0, 1, 2, 1⟩, false, -1, 0, 1, 0, 1⟩,
  ⟨⟨0, -1, 0, 0, -1, -1⟩, false, -1, 0, 0, 0, 0⟩, ⟨⟨-1, 0, -1, 0, 0, -1⟩, false, 1, 0, -1, 0, 0⟩,
  ⟨⟨-1, -1, 0, -1, 0, 0⟩, true, 0, 0, 1, -1, 0⟩, ⟨⟨0, -1, -1, 0, -1, 0⟩, true, 0, -1, 0, 1, 0⟩,
  ⟨⟨0, 0, -1, -1, 0, -1⟩, false, 0, 1, 0, 0, -1⟩, ⟨⟨-1, 0, 0, -1, -1, 0⟩, true, 0, 0, 0, 0, 1⟩,
  ⟨⟨-1, -2, -1, -1, -2, -2⟩, false, -1, 0, 0, 1, -1⟩,
  ⟨⟨-2, -1, -2, -1, -1, -2⟩, false, 1, 1, -1, 0, 0⟩,
  ⟨⟨-2, -2, -1, -2, -1, -1⟩, true, -1, 0, 1, -1, 1⟩,
  ⟨⟨-1, -2, -2, -1, -2, -1⟩, false, 0, -1, -1, 1, 0⟩,
  ⟨⟨-1, -1, -2, -2, -1, -2⟩, false, 1, 1, 0, -1, -1⟩,
  ⟨⟨-2, -1, -1, -2, -2, -1⟩, false, 0, -1, 1, 0, 1⟩, ⟨⟨1, 2, 0, 0, 1, 1⟩, false, -1, 1, 0, 0, -1⟩,
  ⟨⟨1, 1, 2, 0, 0, 1⟩, true, 1, 0, -1, 0, 1⟩, ⟨⟨1, 1, 1, 2, 0, 0⟩, true, -1, 0, 1, -1, 0⟩,
  ⟨⟨0, 1, 1, 1, 2, 0⟩, true, 1, -1, -1, 1, 0⟩, ⟨⟨0, 0, 1, 1, 1, 2⟩, true, 0, 1, 1, -1, -1⟩,
  ⟨⟨2, 0, 0, 1, 1, 1⟩, false, 0, -1, 0, 1, 1⟩, ⟨⟨1, 1, 0, 0, 1, 1⟩, false, -1, 1, 0, 0, 0⟩,
  ⟨⟨1, 1, 1, 0, 0, 1⟩, false, 0, 0, -1, 0, 1⟩, ⟨⟨1, 1, 1, 1, 0, 0⟩, false, 0, 0, 0, -1, 0⟩,
  ⟨⟨0, 1, 1, 1, 1, 0⟩, true, 1, -1, 0, 0, 0⟩, ⟨⟨0, 0, 1, 1, 1, 1⟩, true, 0, 0, 1, 0, -1⟩,
  ⟨⟨1, 0, 0, 1, 1, 1⟩, true, 0, 0, 0, 1, 0⟩]

/-- The 234 sextuples with `T ≤ 35` and norm `±1`, as words in the `η_k`. Printed by
`experiments/path_w_units_cert.py --table`. -/
def table : List Entry := [
  ⟨⟨-2, -2, -2, -2, -2, -1⟩, false, 0, -2, 0, 0, 2⟩,
  ⟨⟨-2, -2, -2, -2, -1, -2⟩, false, 0, 2, 0, -2, 0⟩,
  ⟨⟨-2, -2, -2, -2, -1, -1⟩, false, 1, -1, 0, -1, 1⟩,
  ⟨⟨-2, -2, -2, -1, -2, -2⟩, false, 0, 0, -2, 2, 0⟩,
  ⟨⟨-2, -2, -2, -1, -1, -2⟩, false, 0, 1, -1, -1, 0⟩,
  ⟨⟨-2, -2, -2, -1, -1, -1⟩, true, 1, 0, -1, -1, -1⟩,
  ⟨⟨-2, -2, -1, -2, -2, -2⟩, false, -2, 0, 2, 0, 0⟩,
  ⟨⟨-2, -2, -1, -2, -1, -1⟩, true, -1, 0, 1, -1, 1⟩,
  ⟨⟨-2, -2, -1, -1, -2, -2⟩, true, -1, 0, -1, 1, 1⟩,
  ⟨⟨-2, -2, -1, -1, -1, -2⟩, false, -1, -1, -1, 0, 2⟩,
  ⟨⟨-2, -1, -2, -2, -2, -2⟩, false, 2, 0, 0, 0, 0⟩,
  ⟨⟨-2, -1, -2, -1, -2, -1⟩, true, 1, -1, -1, 1, 1⟩,
  ⟨⟨-2, -1, -2, -1, -1, -2⟩, false, 1, 1, -1, 0, 0⟩,
  ⟨⟨-2, -1, -2, -1, -1, -1⟩, true, 0, -1, -1, 0, 2⟩,
  ⟨⟨-2, -1, -1, -2, -2, -2⟩, false, -1, 1, 1, 0, 0⟩,
  ⟨⟨-2, -1, -1, -2, -2, -1⟩, false, 0, -1, 1, 0, 1⟩,
  ⟨⟨-2, -1, -1, -2, -1, -1⟩, false, 0, 0, 1, -1, 1⟩,
  ⟨⟨-2, -1, -1, -1, -2, -2⟩, false, -1, 2, 0, -1, 1⟩,
  ⟨⟨-2, -1, -1, -1, -2, -1⟩, true, 0, 0, -1, 2, 0⟩,
  ⟨⟨-2, -1, -1, -1, -1, -1⟩, true, 0, 1, 0, -1, 1⟩,
  ⟨⟨-2, -1, -1, -1, 0, -1⟩, true, 2, -1, 0, -1, 1⟩, ⟨⟨-2, -1, -1, 0, -1, -1⟩, true, 0, 2, -1, 0, 0⟩,
  ⟨⟨-2, 0, -1, -1, -1, -1⟩, false, 0, 0, -1, 1, 1⟩,
  ⟨⟨-1, -2, -2, -2, -2, -2⟩, false, 0, 0, 0, 0, -2⟩,
  ⟨⟨-1, -2, -2, -2, -2, -1⟩, false, 0, -1, 1, 0, -1⟩,
  ⟨⟨-1, -2, -2, -2, -1, -1⟩, false, 2, -1, 1, -1, 0⟩,
  ⟨⟨-1, -2, -2, -1, -2, -1⟩, false, 0, -1, -1, 1, 0⟩,
  ⟨⟨-1, -2, -1, -2, -1, -2⟩, false, -1, 1, 1, -1, -1⟩,
  ⟨⟨-1, -2, -1, -2, -1, -1⟩, false, 0, 0, 0, -1, -1⟩,
  ⟨⟨-1, -2, -1, -1, -2, -2⟩, false, -1, 0, 0, 1, -1⟩,
  ⟨⟨-1, -2, -1, -1, -2, -1⟩, true, -1, -1, 0, 1, 0⟩,
  ⟨⟨-1, -2, -1, -1, -1, -2⟩, false, -1, 2, 0, -1, 0⟩,
  ⟨⟨-1, -2, -1, -1, -1, -1⟩, true, -1, -1, 0, 0, 1⟩,
  ⟨⟨-1, -2, -1, -1, -1, 0⟩, true, -1, -1, 2, 0, -1⟩,
  ⟨⟨-1, -2, -1, -1, 0, -1⟩, false, -1, 0, 0, -1, 2⟩,
  ⟨⟨-1, -2, 0, -1, -1, -1⟩, true, -1, 1, 0, -1, 0⟩,
  ⟨⟨-1, -1, -2, -2, -2, -2⟩, false, 1, 0, 0, 1, -1⟩,
  ⟨⟨-1, -1, -2, -2, -2, -1⟩, false, -1, -1, 2, 1, -1⟩,
  ⟨⟨-1, -1, -2, -2, -1, -2⟩, false, 1, 1, 0, -1, -1⟩,
  ⟨⟨-1, -1, -2, -1, -2, -1⟩, false, 2, -1, 0, 0, 0⟩,
  ⟨⟨-1, -1, -2, -1, -1, -2⟩, false, 1, 1, -1, 0, -1⟩,
  ⟨⟨-1, -1, -2, -1, -1, -1⟩, false, 1, 0, -1, 0, -1⟩,
  ⟨⟨-1, -1, -2, -1, -1, 0⟩, true, 0, -1, -1, 0, 0⟩,
  ⟨⟨-1, -1, -2, 0, -1, -1⟩, false, 1, -1, -1, 0, 1⟩,
  ⟨⟨-1, -1, -1, -2, -2, -2⟩, false, 0, 1, -1, 2, -1⟩,
  ⟨⟨-1, -1, -1, -2, -1, -2⟩, false, -1, 0, 2, 0, -1⟩,
  ⟨⟨-1, -1, -1, -2, -1, -1⟩, false, 1, 0, 1, -1, 0⟩,
  ⟨⟨-1, -1, -1, -2, 0, -1⟩, false, 0, 0, 1, -1, -1⟩,
  ⟨⟨-1, -1, -1, -1, -2, -1⟩, false, -1, -1, 1, 1, 0⟩,
  ⟨⟨-1, -1, -1, -1, -2, 0⟩, true, 1, -1, 0, 1, 0⟩,
  ⟨⟨-1, -1, -1, -1, -1, -2⟩, false, 0, 1, -1, 1, -1⟩,
  ⟨⟨-1, -1, -1, -1, -1, -1⟩, false, 0, 0, 0, 0, 0⟩, ⟨⟨-1, -1, -1, -1, -1, 0⟩, true, 0, -1, 1, 0, 0⟩,
  ⟨⟨-1, -1, -1, -1, 0, -1⟩, false, 1, 0, 0, -1, 0⟩, ⟨⟨-1, -1, -1, -1, 0, 0⟩, true, 0, 0, 0, -1, 0⟩,
  ⟨⟨-1, -1, -1, 0, -1, -2⟩, false, 0, 1, -1, -1, -1⟩,
  ⟨⟨-1, -1, -1, 0, -1, -1⟩, true, 0, 0, -1, 0, 0⟩, ⟨⟨-1, -1, -1, 0, -1, 0⟩, true, 1, 0, -1, 1, -1⟩,
  ⟨⟨-1, -1, -1, 0, 0, -1⟩, true, 0, 0, -1, 0, 1⟩, ⟨⟨-1, -1, -1, 0, 0, 0⟩, true, 2, 0, 0, -1, 0⟩,
  ⟨⟨-1, -1, 0, -1, -2, -1⟩, false, -1, -1, -1, 1, 2⟩,
  ⟨⟨-1, -1, 0, -1, -1, -2⟩, false, -1, 0, 0, 2, -1⟩,
  ⟨⟨-1, -1, 0, -1, -1, -1⟩, false, -1, 0, 0, 0, 1⟩,
  ⟨⟨-1, -1, 0, -1, 0, -1⟩, false, -1, -1, 1, 0, 0⟩, ⟨⟨-1, -1, 0, -1, 0, 0⟩, true, 0, 0, 1, -1, 0⟩,
  ⟨⟨-1, -1, 0, 0, -1, -1⟩, true, -1, 1, 0, 0, 0⟩, ⟨⟨-1, -1, 0, 0, -1, 0⟩, true, -1, 0, 1, 1, -1⟩,
  ⟨⟨-1, -1, 0, 0, 0, -1⟩, true, 0, 0, -1, 0, -1⟩, ⟨⟨-1, -1, 0, 0, 0, 0⟩, true, 0, 1, 0, -1, -1⟩,
  ⟨⟨-1, 0, -1, -2, -1, -1⟩, false, -1, 2, 1, -1, 0⟩,
  ⟨⟨-1, 0, -1, -1, -2, -1⟩, false, 0, -1, 2, 0, 0⟩, ⟨⟨-1, 0, -1, -1, -1, -1⟩, false, 0, 1, 0, 0, 0⟩,
  ⟨⟨-1, 0, -1, -1, -1, 0⟩, false, -1, -1, 0, 1, 1⟩, ⟨⟨-1, 0, -1, -1, 0, 0⟩, false, -1, 1, 0, -1, 1⟩,
  ⟨⟨-1, 0, -1, 0, -1, -1⟩, false, 1, 0, 0, -1, 1⟩, ⟨⟨-1, 0, -1, 0, 0, -1⟩, false, 1, 0, -1, 0, 0⟩,
  ⟨⟨-1, 0, -1, 0, 0, 0⟩, true, 0, 1, -1, 0, 0⟩, ⟨⟨-1, 0, 0, -1, -1, -1⟩, false, 0, 0, 0, 1, 0⟩,
  ⟨⟨-1, 0, 0, -1, -1, 0⟩, true, 0, 0, 0, 0, 1⟩, ⟨⟨-1, 0, 0, -1, 0, -1⟩, false, 1, -1, 1, 0, 0⟩,
  ⟨⟨-1, 0, 0, -1, 0, 0⟩, true, -1, -1, 1, 0, 1⟩, ⟨⟨-1, 0, 0, 0, -1, -1⟩, true, -1, -1, 0, 0, 2⟩,
  ⟨⟨-1, 0, 0, 0, -1, 0⟩, true, 0, 0, 1, 0, 0⟩, ⟨⟨-1, 0, 0, 0, 0, -1⟩, false, 0, -1, -1, 1, 1⟩,
  ⟨⟨-1, 0, 0, 0, 0, 0⟩, true, 1, 0, 0, 0, 0⟩, ⟨⟨0, -1, -2, -1, -1, -1⟩, false, 1, 0, -1, 2, -1⟩,
  ⟨⟨0, -1, -1, -2, -1, -1⟩, false, 2, 0, 0, -1, -1⟩,
  ⟨⟨0, -1, -1, -1, -1, -2⟩, false, -1, 1, 1, 0, -1⟩,
  ⟨⟨0, -1, -1, -1, -1, -1⟩, false, 0, 0, 0, 1, -1⟩, ⟨⟨0, -1, -1, -1, -1, 0⟩, false, 1, -1, 0, 0, 0⟩,
  ⟨⟨0, -1, -1, -1, 0, -1⟩, false, 0, 1, 1, -1, 0⟩, ⟨⟨0, -1, -1, -1, 0, 0⟩, false, -1, -1, 2, 0, 0⟩,
  ⟨⟨0, -1, -1, 0, -1, 0⟩, true, 0, -1, 0, 1, 0⟩, ⟨⟨0, -1, -1, 0, 0, -1⟩, false, 0, 1, -1, 1, 0⟩,
  ⟨⟨0, -1, -1, 0, 0, 0⟩, true, 1, -1, 0, 0, 1⟩, ⟨⟨0, -1, 0, -1, -1, -1⟩, false, 0, 1, -1, 0, -1⟩,
  ⟨⟨0, -1, 0, -1, -1, 0⟩, false, 0, -1, -1, 0, 1⟩, ⟨⟨0, -1, 0, -1, 0, 0⟩, false, 0, 0, 0, -1, 1⟩,
  ⟨⟨0, -1, 0, 0, -1, -1⟩, false, -1, 0, 0, 0, 0⟩, ⟨⟨0, -1, 0, 0, -1, 0⟩, true, 0, 0, -1, 1, -1⟩,
  ⟨⟨0, -1, 0, 0, 0, -1⟩, false, -1, 0, 0, 1, 0⟩, ⟨⟨0, -1, 0, 0, 0, 0⟩, true, -1, 0, 1, 0, 0⟩,
  ⟨⟨0, 0, -1, -1, -1, -1⟩, false, 0, 0, 1, 0, -1⟩, ⟨⟨0, 0, -1, -1, -1, 0⟩, false, 0, 0, -1, 2, -1⟩,
  ⟨⟨0, 0, -1, -1, 0, -1⟩, false, 0, 1, 0, 0, -1⟩, ⟨⟨0, 0, -1, -1, 0, 0⟩, false, -1, 0, 1, 0, -1⟩,
  ⟨⟨0, 0, -1, 0, -1, -1⟩, false, 1, 0, 0, -1, -1⟩, ⟨⟨0, 0, -1, 0, -1, 0⟩, false, 0, -1, 0, 0, 0⟩,
  ⟨⟨0, 0, -1, 0, 0, -1⟩, false, 1, 1, 0, -1, 0⟩, ⟨⟨0, 0, -1, 0, 0, 0⟩, false, 0, 0, -1, 1, 0⟩,
  ⟨⟨0, 0, 0, -1, -1, -1⟩, false, 0, 2, 0, -1, 0⟩, ⟨⟨0, 0, 0, -1, -1, 0⟩, false, 1, 0, -1, 1, 0⟩,
  ⟨⟨0, 0, 0, -1, 0, -1⟩, false, 1, 0, 0, 0, -1⟩, ⟨⟨0, 0, 0, -1, 0, 0⟩, false, 0, 1, 0, -1, 0⟩,
  ⟨⟨0, 0, 0, 0, -1, -1⟩, false, -1, 1, 1, -1, 0⟩, ⟨⟨0, 0, 0, 0, -1, 0⟩, true, 0, -1, 0, 0, 1⟩,
  ⟨⟨0, 0, 0, 0, 0, -1⟩, false, 0, 0, 0, 0, -1⟩, ⟨⟨0, 0, 0, 0, 0, 1⟩, true, 0, 0, 0, 0, -1⟩,
  ⟨⟨0, 0, 0, 0, 1, 0⟩, false, 0, -1, 0, 0, 1⟩, ⟨⟨0, 0, 0, 0, 1, 1⟩, true, -1, 1, 1, -1, 0⟩,
  ⟨⟨0, 0, 0, 1, 0, 0⟩, true, 0, 1, 0, -1, 0⟩, ⟨⟨0, 0, 0, 1, 0, 1⟩, true, 1, 0, 0, 0, -1⟩,
  ⟨⟨0, 0, 0, 1, 1, 0⟩, true, 1, 0, -1, 1, 0⟩, ⟨⟨0, 0, 0, 1, 1, 1⟩, true, 0, 2, 0, -1, 0⟩,
  ⟨⟨0, 0, 1, 0, 0, 0⟩, true, 0, 0, -1, 1, 0⟩, ⟨⟨0, 0, 1, 0, 0, 1⟩, true, 1, 1, 0, -1, 0⟩,
  ⟨⟨0, 0, 1, 0, 1, 0⟩, true, 0, -1, 0, 0, 0⟩, ⟨⟨0, 0, 1, 0, 1, 1⟩, true, 1, 0, 0, -1, -1⟩,
  ⟨⟨0, 0, 1, 1, 0, 0⟩, true, -1, 0, 1, 0, -1⟩, ⟨⟨0, 0, 1, 1, 0, 1⟩, true, 0, 1, 0, 0, -1⟩,
  ⟨⟨0, 0, 1, 1, 1, 0⟩, true, 0, 0, -1, 2, -1⟩, ⟨⟨0, 0, 1, 1, 1, 1⟩, true, 0, 0, 1, 0, -1⟩,
  ⟨⟨0, 1, 0, 0, 0, 0⟩, false, -1, 0, 1, 0, 0⟩, ⟨⟨0, 1, 0, 0, 0, 1⟩, true, -1, 0, 0, 1, 0⟩,
  ⟨⟨0, 1, 0, 0, 1, 0⟩, false, 0, 0, -1, 1, -1⟩, ⟨⟨0, 1, 0, 0, 1, 1⟩, true, -1, 0, 0, 0, 0⟩,
  ⟨⟨0, 1, 0, 1, 0, 0⟩, true, 0, 0, 0, -1, 1⟩, ⟨⟨0, 1, 0, 1, 1, 0⟩, true, 0, -1, -1, 0, 1⟩,
  ⟨⟨0, 1, 0, 1, 1, 1⟩, true, 0, 1, -1, 0, -1⟩, ⟨⟨0, 1, 1, 0, 0, 0⟩, false, 1, -1, 0, 0, 1⟩,
  ⟨⟨0, 1, 1, 0, 0, 1⟩, true, 0, 1, -1, 1, 0⟩, ⟨⟨0, 1, 1, 0, 1, 0⟩, false, 0, -1, 0, 1, 0⟩,
  ⟨⟨0, 1, 1, 1, 0, 0⟩, true, -1, -1, 2, 0, 0⟩, ⟨⟨0, 1, 1, 1, 0, 1⟩, true, 0, 1, 1, -1, 0⟩,
  ⟨⟨0, 1, 1, 1, 1, 0⟩, true, 1, -1, 0, 0, 0⟩, ⟨⟨0, 1, 1, 1, 1, 1⟩, true, 0, 0, 0, 1, -1⟩,
  ⟨⟨0, 1, 1, 1, 1, 2⟩, true, -1, 1, 1, 0, -1⟩, ⟨⟨0, 1, 1, 2, 1, 1⟩, true, 2, 0, 0, -1, -1⟩,
  ⟨⟨0, 1, 2, 1, 1, 1⟩, true, 1, 0, -1, 2, -1⟩, ⟨⟨1, 0, 0, 0, 0, 0⟩, false, 1, 0, 0, 0, 0⟩,
  ⟨⟨1, 0, 0, 0, 0, 1⟩, true, 0, -1, -1, 1, 1⟩, ⟨⟨1, 0, 0, 0, 1, 0⟩, false, 0, 0, 1, 0, 0⟩,
  ⟨⟨1, 0, 0, 0, 1, 1⟩, false, -1, -1, 0, 0, 2⟩, ⟨⟨1, 0, 0, 1, 0, 0⟩, false, -1, -1, 1, 0, 1⟩,
  ⟨⟨1, 0, 0, 1, 0, 1⟩, true, 1, -1, 1, 0, 0⟩, ⟨⟨1, 0, 0, 1, 1, 0⟩, false, 0, 0, 0, 0, 1⟩,
  ⟨⟨1, 0, 0, 1, 1, 1⟩, true, 0, 0, 0, 1, 0⟩, ⟨⟨1, 0, 1, 0, 0, 0⟩, false, 0, 1, -1, 0, 0⟩,
  ⟨⟨1, 0, 1, 0, 0, 1⟩, true, 1, 0, -1, 0, 0⟩, ⟨⟨1, 0, 1, 0, 1, 1⟩, true, 1, 0, 0, -1, 1⟩,
  ⟨⟨1, 0, 1, 1, 0, 0⟩, true, -1, 1, 0, -1, 1⟩, ⟨⟨1, 0, 1, 1, 1, 0⟩, true, -1, -1, 0, 1, 1⟩,
  ⟨⟨1, 0, 1, 1, 1, 1⟩, true, 0, 1, 0, 0, 0⟩, ⟨⟨1, 0, 1, 1, 2, 1⟩, true, 0, -1, 2, 0, 0⟩,
  ⟨⟨1, 0, 1, 2, 1, 1⟩, true, -1, 2, 1, -1, 0⟩, ⟨⟨1, 1, 0, 0, 0, 0⟩, false, 0, 1, 0, -1, -1⟩,
  ⟨⟨1, 1, 0, 0, 0, 1⟩, false, 0, 0, -1, 0, -1⟩, ⟨⟨1, 1, 0, 0, 1, 0⟩, false, -1, 0, 1, 1, -1⟩,
  ⟨⟨1, 1, 0, 0, 1, 1⟩, false, -1, 1, 0, 0, 0⟩, ⟨⟨1, 1, 0, 1, 0, 0⟩, false, 0, 0, 1, -1, 0⟩,
  ⟨⟨1, 1, 0, 1, 0, 1⟩, true, -1, -1, 1, 0, 0⟩, ⟨⟨1, 1, 0, 1, 1, 1⟩, true, -1, 0, 0, 0, 1⟩,
  ⟨⟨1, 1, 0, 1, 1, 2⟩, true, -1, 0, 0, 2, -1⟩, ⟨⟨1, 1, 0, 1, 2, 1⟩, true, -1, -1, -1, 1, 2⟩,
  ⟨⟨1, 1, 1, 0, 0, 0⟩, false, 2, 0, 0, -1, 0⟩, ⟨⟨1, 1, 1, 0, 0, 1⟩, false, 0, 0, -1, 0, 1⟩,
  ⟨⟨1, 1, 1, 0, 1, 0⟩, false, 1, 0, -1, 1, -1⟩, ⟨⟨1, 1, 1, 0, 1, 1⟩, false, 0, 0, -1, 0, 0⟩,
  ⟨⟨1, 1, 1, 0, 1, 2⟩, true, 0, 1, -1, -1, -1⟩, ⟨⟨1, 1, 1, 1, 0, 0⟩, false, 0, 0, 0, -1, 0⟩,
  ⟨⟨1, 1, 1, 1, 0, 1⟩, true, 1, 0, 0, -1, 0⟩, ⟨⟨1, 1, 1, 1, 1, 0⟩, false, 0, -1, 1, 0, 0⟩,
  ⟨⟨1, 1, 1, 1, 1, 1⟩, true, 0, 0, 0, 0, 0⟩, ⟨⟨1, 1, 1, 1, 1, 2⟩, true, 0, 1, -1, 1, -1⟩,
  ⟨⟨1, 1, 1, 1, 2, 0⟩, false, 1, -1, 0, 1, 0⟩, ⟨⟨1, 1, 1, 1, 2, 1⟩, true, -1, -1, 1, 1, 0⟩,
  ⟨⟨1, 1, 1, 2, 0, 1⟩, true, 0, 0, 1, -1, -1⟩, ⟨⟨1, 1, 1, 2, 1, 1⟩, true, 1, 0, 1, -1, 0⟩,
  ⟨⟨1, 1, 1, 2, 1, 2⟩, true, -1, 0, 2, 0, -1⟩, ⟨⟨1, 1, 1, 2, 2, 2⟩, true, 0, 1, -1, 2, -1⟩,
  ⟨⟨1, 1, 2, 0, 1, 1⟩, true, 1, -1, -1, 0, 1⟩, ⟨⟨1, 1, 2, 1, 1, 0⟩, false, 0, -1, -1, 0, 0⟩,
  ⟨⟨1, 1, 2, 1, 1, 1⟩, true, 1, 0, -1, 0, -1⟩, ⟨⟨1, 1, 2, 1, 1, 2⟩, true, 1, 1, -1, 0, -1⟩,
  ⟨⟨1, 1, 2, 1, 2, 1⟩, true, 2, -1, 0, 0, 0⟩, ⟨⟨1, 1, 2, 2, 1, 2⟩, true, 1, 1, 0, -1, -1⟩,
  ⟨⟨1, 1, 2, 2, 2, 1⟩, true, -1, -1, 2, 1, -1⟩, ⟨⟨1, 1, 2, 2, 2, 2⟩, true, 1, 0, 0, 1, -1⟩,
  ⟨⟨1, 2, 0, 1, 1, 1⟩, false, -1, 1, 0, -1, 0⟩, ⟨⟨1, 2, 1, 1, 0, 1⟩, true, -1, 0, 0, -1, 2⟩,
  ⟨⟨1, 2, 1, 1, 1, 0⟩, false, -1, -1, 2, 0, -1⟩, ⟨⟨1, 2, 1, 1, 1, 1⟩, false, -1, -1, 0, 0, 1⟩,
  ⟨⟨1, 2, 1, 1, 1, 2⟩, true, -1, 2, 0, -1, 0⟩, ⟨⟨1, 2, 1, 1, 2, 1⟩, false, -1, -1, 0, 1, 0⟩,
  ⟨⟨1, 2, 1, 1, 2, 2⟩, true, -1, 0, 0, 1, -1⟩, ⟨⟨1, 2, 1, 2, 1, 1⟩, true, 0, 0, 0, -1, -1⟩,
  ⟨⟨1, 2, 1, 2, 1, 2⟩, true, -1, 1, 1, -1, -1⟩, ⟨⟨1, 2, 2, 1, 2, 1⟩, true, 0, -1, -1, 1, 0⟩,
  ⟨⟨1, 2, 2, 2, 1, 1⟩, true, 2, -1, 1, -1, 0⟩, ⟨⟨1, 2, 2, 2, 2, 1⟩, true, 0, -1, 1, 0, -1⟩,
  ⟨⟨1, 2, 2, 2, 2, 2⟩, true, 0, 0, 0, 0, -2⟩, ⟨⟨2, 0, 1, 1, 1, 1⟩, true, 0, 0, -1, 1, 1⟩,
  ⟨⟨2, 1, 1, 0, 1, 1⟩, false, 0, 2, -1, 0, 0⟩, ⟨⟨2, 1, 1, 1, 0, 1⟩, false, 2, -1, 0, -1, 1⟩,
  ⟨⟨2, 1, 1, 1, 1, 1⟩, false, 0, 1, 0, -1, 1⟩, ⟨⟨2, 1, 1, 1, 2, 1⟩, false, 0, 0, -1, 2, 0⟩,
  ⟨⟨2, 1, 1, 1, 2, 2⟩, true, -1, 2, 0, -1, 1⟩, ⟨⟨2, 1, 1, 2, 1, 1⟩, true, 0, 0, 1, -1, 1⟩,
  ⟨⟨2, 1, 1, 2, 2, 1⟩, true, 0, -1, 1, 0, 1⟩, ⟨⟨2, 1, 1, 2, 2, 2⟩, true, -1, 1, 1, 0, 0⟩,
  ⟨⟨2, 1, 2, 1, 1, 1⟩, false, 0, -1, -1, 0, 2⟩, ⟨⟨2, 1, 2, 1, 1, 2⟩, true, 1, 1, -1, 0, 0⟩,
  ⟨⟨2, 1, 2, 1, 2, 1⟩, false, 1, -1, -1, 1, 1⟩, ⟨⟨2, 1, 2, 2, 2, 2⟩, true, 2, 0, 0, 0, 0⟩,
  ⟨⟨2, 2, 1, 1, 1, 2⟩, true, -1, -1, -1, 0, 2⟩, ⟨⟨2, 2, 1, 1, 2, 2⟩, false, -1, 0, -1, 1, 1⟩,
  ⟨⟨2, 2, 1, 2, 1, 1⟩, false, -1, 0, 1, -1, 1⟩, ⟨⟨2, 2, 1, 2, 2, 2⟩, true, -2, 0, 2, 0, 0⟩,
  ⟨⟨2, 2, 2, 1, 1, 1⟩, false, 1, 0, -1, -1, -1⟩, ⟨⟨2, 2, 2, 1, 1, 2⟩, true, 0, 1, -1, -1, 0⟩,
  ⟨⟨2, 2, 2, 1, 2, 2⟩, true, 0, 0, -2, 2, 0⟩, ⟨⟨2, 2, 2, 2, 1, 1⟩, true, 1, -1, 0, -1, 1⟩,
  ⟨⟨2, 2, 2, 2, 1, 2⟩, true, 0, 2, 0, -2, 0⟩, ⟨⟨2, 2, 2, 2, 2, 1⟩, true, 0, -2, 0, 0, 2⟩]

set_option Elab.async false

/-- Each line of the table of reducing units is right (a computation). -/
theorem redTable_ok : ∀ t ∈ redTable, word t.neg t.a t.b t.c t.d t.e = t.x := by decide +kernel

/-- The 30 reducing units are five units and their conjugates. -/
theorem redTable_shifts : redTable.map Entry.x =
    (([⟨1, 2, 0, 0, 1, 2⟩, ⟨0, -1, 0, 0, -1, -1⟩, ⟨-1, -2, -1, -1, -2, -2⟩, ⟨1, 2, 0, 0, 1, 1⟩,
      ⟨1, 1, 0, 0, 1, 1⟩] : List R6).flatMap fun s =>
        [s, sh s, sh (sh s), sh (sh (sh s)), sh (sh (sh (sh s))), sh (sh (sh (sh (sh s))))]) := by
  decide +kernel

/-- Each line of the table of small units is right (a computation). -/
theorem table_ok : ∀ t ∈ table, word t.neg t.a t.b t.c t.d t.e = t.x := by decide +kernel

/-- The whole numbers from `−2` to `2`. -/
def rng : List ℤ := [-2, -1, 0, 1, 2]

/-- The statement checked at each point of the box: if `T x ≤ 35` then `x` is in the table or
its norm is not `±1`. -/
def BoxOK (x : R6) : Prop := T x ≤ 35 → (∃ t ∈ table, t.x = x) ∨ (Nm x).natAbs ≠ 1

instance (x : R6) : Decidable (BoxOK x) :=
  inferInstanceAs (Decidable (T x ≤ 35 → (∃ t ∈ table, t.x = x) ∨ (Nm x).natAbs ≠ 1))

/-- The box, first component `−2` (a computation: `T` is evaluated at each of the 3,125 points;
the table is searched, and if necessary the norm evaluated, only where `T ≤ 35`). The box is
cut into five slices because one kernel computation keeps all its intermediate results in
memory. -/
theorem box_m2 : ∀ b ∈ rng, ∀ c ∈ rng, ∀ d ∈ rng, ∀ e ∈ rng, ∀ f ∈ rng,
    BoxOK ⟨-2, b, c, d, e, f⟩ := by decide +kernel

/-- The box, first component `−1`. -/
theorem box_m1 : ∀ b ∈ rng, ∀ c ∈ rng, ∀ d ∈ rng, ∀ e ∈ rng, ∀ f ∈ rng,
    BoxOK ⟨-1, b, c, d, e, f⟩ := by decide +kernel

/-- The box, first component `0`. -/
theorem box_0 : ∀ b ∈ rng, ∀ c ∈ rng, ∀ d ∈ rng, ∀ e ∈ rng, ∀ f ∈ rng,
    BoxOK ⟨0, b, c, d, e, f⟩ := by decide +kernel

/-- The box, first component `1`. -/
theorem box_1 : ∀ b ∈ rng, ∀ c ∈ rng, ∀ d ∈ rng, ∀ e ∈ rng, ∀ f ∈ rng,
    BoxOK ⟨1, b, c, d, e, f⟩ := by decide +kernel

/-- The box, first component `2`. -/
theorem box_2 : ∀ b ∈ rng, ∀ c ∈ rng, ∀ d ∈ rng, ∀ e ∈ rng, ∀ f ∈ rng,
    BoxOK ⟨2, b, c, d, e, f⟩ := by decide +kernel

/-- **The box**: among the 15,625 sextuples with components between `−2` and `2`, those with
`T ≤ 35` are in the table or do not have norm `±1` (343 points have `T ≤ 35`: zero, the 234 of
the table, and 108 with norm `±13, ±25, ±27, ±53, ±64` or `±79`). -/
theorem box_check : ∀ a ∈ rng, ∀ b ∈ rng, ∀ c ∈ rng, ∀ d ∈ rng, ∀ e ∈ rng, ∀ f ∈ rng,
    BoxOK ⟨a, b, c, d, e, f⟩ := by
  intro a ha
  simp only [rng, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  exacts [box_m2, box_m1, box_0, box_1, box_2]

/-! ### Reduced units are small -/

/-- **Reduced units are small**: if none of the 30 reducing units lowers `T u`, then
`T u · T u⁻¹ ≤ 1279`. -/
theorem T_mul_T_le {u w : R6} (huw : u * w = 1) (h : ∀ t ∈ redTable, T u ≤ T (u * t.x)) :
    T u * T w ≤ 1279 := by
  have key := reduction_identity u w
  have e1 : T (u * w) = 6 := by rw [huw, T_one]
  simp only [redTable, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at h
  simp only [T_mul_eq] at key e1 h
  obtain ⟨h00, h01, h02, h03, h04, h05, h10, h11, h12, h13, h14, h15, h20, h21, h22, h23, h24,
    h25, h30, h31, h32, h33, h34, h35, h40, h41, h42, h43, h44, h45⟩ := h
  have a00 : 0 ≤ (TM u ⟨1, 2, 0, 0, 1, 2⟩ - T u) * TM ⟨-7, -16, -1, -4, -11, -14⟩ w :=
    mul_nonneg (sub_nonneg.2 h00) (T_nonneg _)
  have a01 : 0 ≤ (TM u ⟨2, 1, 2, 0, 0, 1⟩ - T u) * TM ⟨-14, -7, -16, -1, -4, -11⟩ w :=
    mul_nonneg (sub_nonneg.2 h01) (T_nonneg _)
  have a02 : 0 ≤ (TM u ⟨1, 2, 1, 2, 0, 0⟩ - T u) * TM ⟨-11, -14, -7, -16, -1, -4⟩ w :=
    mul_nonneg (sub_nonneg.2 h02) (T_nonneg _)
  have a03 : 0 ≤ (TM u ⟨0, 1, 2, 1, 2, 0⟩ - T u) * TM ⟨-4, -11, -14, -7, -16, -1⟩ w :=
    mul_nonneg (sub_nonneg.2 h03) (T_nonneg _)
  have a04 : 0 ≤ (TM u ⟨0, 0, 1, 2, 1, 2⟩ - T u) * TM ⟨-1, -4, -11, -14, -7, -16⟩ w :=
    mul_nonneg (sub_nonneg.2 h04) (T_nonneg _)
  have a05 : 0 ≤ (TM u ⟨2, 0, 0, 1, 2, 1⟩ - T u) * TM ⟨-16, -1, -4, -11, -14, -7⟩ w :=
    mul_nonneg (sub_nonneg.2 h05) (T_nonneg _)
  have a10 : 0 ≤ (TM u ⟨0, -1, 0, 0, -1, -1⟩ - T u) * TM ⟨-7, -16, -1, -4, -11, -14⟩ w :=
    mul_nonneg (sub_nonneg.2 h10) (T_nonneg _)
  have a11 : 0 ≤ (TM u ⟨-1, 0, -1, 0, 0, -1⟩ - T u) * TM ⟨-14, -7, -16, -1, -4, -11⟩ w :=
    mul_nonneg (sub_nonneg.2 h11) (T_nonneg _)
  have a12 : 0 ≤ (TM u ⟨-1, -1, 0, -1, 0, 0⟩ - T u) * TM ⟨-11, -14, -7, -16, -1, -4⟩ w :=
    mul_nonneg (sub_nonneg.2 h12) (T_nonneg _)
  have a13 : 0 ≤ (TM u ⟨0, -1, -1, 0, -1, 0⟩ - T u) * TM ⟨-4, -11, -14, -7, -16, -1⟩ w :=
    mul_nonneg (sub_nonneg.2 h13) (T_nonneg _)
  have a14 : 0 ≤ (TM u ⟨0, 0, -1, -1, 0, -1⟩ - T u) * TM ⟨-1, -4, -11, -14, -7, -16⟩ w :=
    mul_nonneg (sub_nonneg.2 h14) (T_nonneg _)
  have a15 : 0 ≤ (TM u ⟨-1, 0, 0, -1, -1, 0⟩ - T u) * TM ⟨-16, -1, -4, -11, -14, -7⟩ w :=
    mul_nonneg (sub_nonneg.2 h15) (T_nonneg _)
  have a20 : 0 ≤ (TM u ⟨-1, -2, -1, -1, -2, -2⟩ - T u) * TM ⟨-7, -16, -1, -4, -11, -14⟩ w :=
    mul_nonneg (sub_nonneg.2 h20) (T_nonneg _)
  have a21 : 0 ≤ (TM u ⟨-2, -1, -2, -1, -1, -2⟩ - T u) * TM ⟨-14, -7, -16, -1, -4, -11⟩ w :=
    mul_nonneg (sub_nonneg.2 h21) (T_nonneg _)
  have a22 : 0 ≤ (TM u ⟨-2, -2, -1, -2, -1, -1⟩ - T u) * TM ⟨-11, -14, -7, -16, -1, -4⟩ w :=
    mul_nonneg (sub_nonneg.2 h22) (T_nonneg _)
  have a23 : 0 ≤ (TM u ⟨-1, -2, -2, -1, -2, -1⟩ - T u) * TM ⟨-4, -11, -14, -7, -16, -1⟩ w :=
    mul_nonneg (sub_nonneg.2 h23) (T_nonneg _)
  have a24 : 0 ≤ (TM u ⟨-1, -1, -2, -2, -1, -2⟩ - T u) * TM ⟨-1, -4, -11, -14, -7, -16⟩ w :=
    mul_nonneg (sub_nonneg.2 h24) (T_nonneg _)
  have a25 : 0 ≤ (TM u ⟨-2, -1, -1, -2, -2, -1⟩ - T u) * TM ⟨-16, -1, -4, -11, -14, -7⟩ w :=
    mul_nonneg (sub_nonneg.2 h25) (T_nonneg _)
  have a30 : 0 ≤ (TM u ⟨1, 2, 0, 0, 1, 1⟩ - T u) * TM ⟨-7, -16, -1, -4, -11, -14⟩ w :=
    mul_nonneg (sub_nonneg.2 h30) (T_nonneg _)
  have a31 : 0 ≤ (TM u ⟨1, 1, 2, 0, 0, 1⟩ - T u) * TM ⟨-14, -7, -16, -1, -4, -11⟩ w :=
    mul_nonneg (sub_nonneg.2 h31) (T_nonneg _)
  have a32 : 0 ≤ (TM u ⟨1, 1, 1, 2, 0, 0⟩ - T u) * TM ⟨-11, -14, -7, -16, -1, -4⟩ w :=
    mul_nonneg (sub_nonneg.2 h32) (T_nonneg _)
  have a33 : 0 ≤ (TM u ⟨0, 1, 1, 1, 2, 0⟩ - T u) * TM ⟨-4, -11, -14, -7, -16, -1⟩ w :=
    mul_nonneg (sub_nonneg.2 h33) (T_nonneg _)
  have a34 : 0 ≤ (TM u ⟨0, 0, 1, 1, 1, 2⟩ - T u) * TM ⟨-1, -4, -11, -14, -7, -16⟩ w :=
    mul_nonneg (sub_nonneg.2 h34) (T_nonneg _)
  have a35 : 0 ≤ (TM u ⟨2, 0, 0, 1, 1, 1⟩ - T u) * TM ⟨-16, -1, -4, -11, -14, -7⟩ w :=
    mul_nonneg (sub_nonneg.2 h35) (T_nonneg _)
  have a40 : 0 ≤ (TM u ⟨1, 1, 0, 0, 1, 1⟩ - T u) * TM ⟨-7, -16, -1, -4, -11, -14⟩ w :=
    mul_nonneg (sub_nonneg.2 h40) (T_nonneg _)
  have a41 : 0 ≤ (TM u ⟨1, 1, 1, 0, 0, 1⟩ - T u) * TM ⟨-14, -7, -16, -1, -4, -11⟩ w :=
    mul_nonneg (sub_nonneg.2 h41) (T_nonneg _)
  have a42 : 0 ≤ (TM u ⟨1, 1, 1, 1, 0, 0⟩ - T u) * TM ⟨-11, -14, -7, -16, -1, -4⟩ w :=
    mul_nonneg (sub_nonneg.2 h42) (T_nonneg _)
  have a43 : 0 ≤ (TM u ⟨0, 1, 1, 1, 1, 0⟩ - T u) * TM ⟨-4, -11, -14, -7, -16, -1⟩ w :=
    mul_nonneg (sub_nonneg.2 h43) (T_nonneg _)
  have a44 : 0 ≤ (TM u ⟨0, 0, 1, 1, 1, 1⟩ - T u) * TM ⟨-1, -4, -11, -14, -7, -16⟩ w :=
    mul_nonneg (sub_nonneg.2 h44) (T_nonneg _)
  have a45 : 0 ≤ (TM u ⟨1, 0, 0, 1, 1, 1⟩ - T u) * TM ⟨-16, -1, -4, -11, -14, -7⟩ w :=
    mul_nonneg (sub_nonneg.2 h45) (T_nonneg _)
  have b1 : 0 ≤ TM u (sh w) := T_nonneg _
  have b2 : 0 ≤ TM u (sh (sh w)) := T_nonneg _
  have b3 : 0 ≤ TM u (sh (sh (sh w))) := T_nonneg _
  have b4 : 0 ≤ TM u (sh (sh (sh (sh w)))) := T_nonneg _
  linarith

/-- So one of `T u`, `T u⁻¹` is at most 35. -/
theorem small_or_small {u w : R6} (huw : u * w = 1) (h : ∀ t ∈ redTable, T u ≤ T (u * t.x)) :
    T u ≤ 35 ∨ T w ≤ 35 := by
  have h1 := T_mul_T_le huw h
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  nlinarith [hcon.1, hcon.2]

/-! ### The numbers with `T ≤ 35` -/

/-- The first component is bounded by the trace form: `27·T − 117·x0²` is a sum of squares. -/
theorem thirteen_sq_x0_le (x : R6) : 13 * x.x0 ^ 2 ≤ 3 * T x := by
  have h : 0 ≤ 27 * T x - 117 * x.x0 ^ 2 := by
    have e : 27 * T x - 117 * x.x0 ^ 2 =
        3 * (3 * ((3 * x.x1 - 2 * x.x0) ^ 2 + (3 * x.x2 - 2 * x.x0) ^ 2 +
            (3 * x.x3 - 2 * x.x0) ^ 2 + (3 * x.x4 - 2 * x.x0) ^ 2 + (3 * x.x5 - 2 * x.x0) ^ 2) +
          2 * ((3 * x.x1 - 3 * x.x2) ^ 2 + (3 * x.x1 - 3 * x.x3) ^ 2 + (3 * x.x1 - 3 * x.x4) ^ 2 +
            (3 * x.x1 - 3 * x.x5) ^ 2 + (3 * x.x2 - 3 * x.x3) ^ 2 + (3 * x.x2 - 3 * x.x4) ^ 2 +
            (3 * x.x2 - 3 * x.x5) ^ 2 + (3 * x.x3 - 3 * x.x4) ^ 2 + (3 * x.x3 - 3 * x.x5) ^ 2 +
            (3 * x.x4 - 3 * x.x5) ^ 2)) := by
      simp only [T]; ring
    rw [e]; positivity
  linarith

theorem thirteen_sq_x1_le (x : R6) : 13 * x.x1 ^ 2 ≤ 3 * T x := by
  simpa only [T_sh, sh_x0, sh_x1, sh_x2, sh_x3, sh_x4, sh_x5] using
    thirteen_sq_x0_le (sh (sh (sh (sh (sh x)))))

theorem thirteen_sq_x2_le (x : R6) : 13 * x.x2 ^ 2 ≤ 3 * T x := by
  simpa only [T_sh, sh_x0, sh_x1, sh_x2, sh_x3, sh_x4, sh_x5] using
    thirteen_sq_x0_le (sh (sh (sh (sh x))))

theorem thirteen_sq_x3_le (x : R6) : 13 * x.x3 ^ 2 ≤ 3 * T x := by
  simpa only [T_sh, sh_x0, sh_x1, sh_x2, sh_x3, sh_x4, sh_x5] using
    thirteen_sq_x0_le (sh (sh (sh x)))

theorem thirteen_sq_x4_le (x : R6) : 13 * x.x4 ^ 2 ≤ 3 * T x := by
  simpa only [T_sh, sh_x0, sh_x1, sh_x2, sh_x3, sh_x4, sh_x5] using
    thirteen_sq_x0_le (sh (sh x))

theorem thirteen_sq_x5_le (x : R6) : 13 * x.x5 ^ 2 ≤ 3 * T x := by
  simpa only [T_sh, sh_x0, sh_x1, sh_x2, sh_x3, sh_x4, sh_x5] using thirteen_sq_x0_le (sh x)

theorem mem_rng_of_sq {a t : ℤ} (h1 : 13 * a ^ 2 ≤ 3 * t) (h2 : t ≤ 35) : a ∈ rng := by
  have h3 : a ^ 2 ≤ 8 := by linarith
  have h4 : -2 ≤ a := by nlinarith
  have h5 : a ≤ 2 := by nlinarith
  simp only [rng, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- **The list**: a number with `T ≤ 35` and norm `±1` is in the table. -/
theorem small_mem (x : R6) (hT : T x ≤ 35) (hN : (Nm x).natAbs = 1) : ∃ t ∈ table, t.x = x := by
  have h0 := mem_rng_of_sq (thirteen_sq_x0_le x) hT
  have h1 := mem_rng_of_sq (thirteen_sq_x1_le x) hT
  have h2 := mem_rng_of_sq (thirteen_sq_x2_le x) hT
  have h3 := mem_rng_of_sq (thirteen_sq_x3_le x) hT
  have h4 := mem_rng_of_sq (thirteen_sq_x4_le x) hT
  have h5 := mem_rng_of_sq (thirteen_sq_x5_le x) hT
  obtain ⟨a, b, c, d, e, f⟩ := x
  exact (box_check a h0 b h1 c h2 d h3 e h4 f h5 hT).resolve_right (not_not.mpr hN)

/-- A unit with `T ≤ 35` is `± η₂^a · η₃^b · η₄^c · η₅^d · η₆^e`. -/
theorem isStd_of_small {u : R6ˣ} (h : T (u : R6) ≤ 35) : IsStd u := by
  have hN : (Nm (u : R6)).natAbs = 1 := by
    rcases (isUnit_iff_Nm _).mp u.isUnit with h1 | h1 <;> rw [h1] <;> rfl
  obtain ⟨t, ht, hx⟩ := small_mem _ h hN
  have e : u = stdUnit t.neg t.a t.b t.c t.d t.e :=
    Units.ext (by rw [val_stdUnit, table_ok t ht, hx])
  rw [e]
  exact isStd_stdUnit _ _ _ _ _ _

/-! ### All units -/

/-- The induction: units with `T ≤ n`. -/
theorem isStd_aux (n : ℕ) : ∀ u : R6ˣ, T (u : R6) ≤ n → IsStd u := by
  induction n with
  | zero =>
    intro u h
    exact isStd_of_small (h.trans (by norm_num))
  | succ n ih =>
    intro u h
    push_cast at h
    by_cases hr : ∃ t ∈ redTable, T ((u : R6) * t.x) < T (u : R6)
    · obtain ⟨t, ht, hlt⟩ := hr
      have hv : ((u * stdUnit t.neg t.a t.b t.c t.d t.e : R6ˣ) : R6) = (u : R6) * t.x := by
        rw [Units.val_mul, val_stdUnit, redTable_ok t ht]
      have h' : IsStd (u * stdUnit t.neg t.a t.b t.c t.d t.e) := ih _ (by rw [hv]; omega)
      have e : u = u * stdUnit t.neg t.a t.b t.c t.d t.e * (stdUnit t.neg t.a t.b t.c t.d t.e)⁻¹ :=
        (mul_inv_cancel_right u _).symm
      rw [e]
      exact isStd_mul h' (isStd_inv (isStd_stdUnit _ _ _ _ _ _))
    · have hr' : ∀ t ∈ redTable, T (u : R6) ≤ T ((u : R6) * t.x) := fun t ht =>
        not_lt.mp fun hlt => hr ⟨t, ht, hlt⟩
      rcases small_or_small u.mul_inv hr' with hs | hs
      · exact isStd_of_small hs
      · have h3 := isStd_inv (isStd_of_small (u := u⁻¹) hs)
        rwa [inv_inv] at h3

/-- **Every number with an inverse is `± η₂^a · η₃^b · η₄^c · η₅^d · η₆^e`.** -/
theorem unit_eq (u : R6ˣ) : IsStd u :=
  isStd_aux (T (u : R6)).toNat u (by have := T_nonneg (u : R6); omega)

end Fermat.Thirteen.Six

#print axioms Fermat.Thirteen.Six.unit_eq
