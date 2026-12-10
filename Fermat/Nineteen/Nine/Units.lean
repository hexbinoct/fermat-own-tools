import Fermat.Nineteen.Nine.Basic
import Fermat.Nineteen.Nine.UnitTabAll

/-!
# The units of the numbers with nine components

The numbers are the nonuples of integers of `Fermat/Nineteen/Nine/Basic.lean`
(`(x0, …, x8) = x0·t₁ + x1·t₂ + x2·t₄ + x3·t₈ + x4·t₃ + x5·t₆ + x6·t₇ + x7·t₅ + x8·t₉`, with
`1 = (−1, …, −1)`). Everything in this file is built from whole numbers only: `ℤ`, `ℕ`, the
nonuples, the group of nonuples that have an inverse, and the whole numbers modulo `q`
(`ZMod q`, in one section). No real numbers, no number fields, no polynomials, no logarithms.

## What is proved

**`unit_eq`: every number with an inverse is
`± η₂^a₂ · η₃^a₃ · η₄^a₄ · η₅^a₅ · η₆^a₆ · η₇^a₇ · η₈^a₈ · η₉^a₉`** with integers `a₂, …, a₉`,
where

    η₂ = t₁,  η₃ = 1 + t₂,  η₄ = t₁ + t₃,  η₅ = 1 + t₂ + t₄,  η₆ = t₁ + t₃ + t₅,
    η₇ = 1 + t₂ + t₄ + t₆,  η₈ = t₁ + t₃ + t₅ + t₇,  η₉ = 1 + t₂ + t₄ + t₆ + t₈

(the classical "circular" units: in the usual reading,
`η_k = (ζ^k − ζ^(−k)) / (ζ − ζ⁻¹) = ζ^(k−1) + ζ^(k−3) + … + ζ^(−(k−1))`).

This is classical: in the usual language it says that the circular units are all the units of
the real field of the 19th roots of unity, which is Dirichlet's unit theorem together with the
fact that the class number of that field is one. Neither is used: the proof below is a finite
computation, of the same shape as the one for eight components at 17
(`Fermat/Seventeen/Eight/Units.lean`), except that the small numbers are not looked up in a
table of words: each of them comes with a certificate that it has no inverse or that a listed
unit makes it smaller.

## How

**The reduction identity** (`reduction_identity`). There are eight units `s₁, …, s₈`, a unit `v`
(the multiplier) and whole numbers `k₁, …, k₈ > 0`, `c₀ > 0`, `A₁, …, A₈ ≥ 0`, `M > 0`, such
that for all nonuples `u`, `y`, writing `σ` for the conjugation `sh`,

    c₀·T(u)·T(y) + Σ_i k_i · Σ_j [T(u·σ^j s_i) − T(u)]·T(σ^j v·y) + Σ_d A_d·T(u·σ^d y)
        = M·T(u·y),

with `i = 1..8`, `j = 0..8`, `d = 1..8`. It is an identity between integer polynomials in the
eighteen components. The reason it holds: `T(x)` is the sum of the nine conjugates of `x²`, so
for any `s` and `v`

    Σ_j [T(u·σ^j s) − T(u)]·T(σ^j v·y) = Σ_d [T(s·σ^d v) − T(v)]·T(u·σ^d y)

(`red_generic`: both sides, written out with the conjugates of `u²`, `s²`, `v²`, `y²`, are the
same sum of products; `red_aux1` … `red_aux8` are the eight cases, with the nine whole numbers
on the right computed), and `T(u)·T(y) = Σ_d T(u·σ^d y)` (`T_mul_T`). After that the identity is
linear arithmetic: the weights `k_i` make the coefficient of `T(u·σ^d y)` equal to `−c₀ − A_d`
with `A_d ≥ 0` for `d ≠ 0`. The units `s_i`, `v` and the weights were found by a linear
programme and made exact, in whole numbers, by `experiments/path_x_units19.py`, which also
prints the numbers of this file.

**Reduced units are small** (`T_mul_T_le`, `small_or_small`). If `u·w = 1` and none of the 72
units `σ^j s_i` lowers `T(u)`, every term on the left with `y = w` is `≥ 0`, and `T(1) = 9`, so
`c₀·T(u)·T(w) ≤ 9M`, that is `T(u)·T(w) ≤ 83507 < 289²`: one of `T(u)`, `T(w)` is at most 288.

**The small numbers** (`canon_small`). A conjugate of a standard unit is standard (`isStd_shU`,
from the table `shTab` of the conjugates of the `η_k`), and so is its negative; every nonuple
has a conjugate whose first component is the largest in absolute value, and it or its negative
is *canonical* (`Canon`: `|x_i| ≤ x0`; `canon_induction`). So only the canonical nonuples have
to be looked at. `19·x0² ≤ 3·T(x)` (`nineteen_sq_x0_le`), so `1 ≤ x0 ≤ 6`.

There are 298,418 canonical nonuples with `T ≤ 288` (computed, `tools/gen_nine_units.py`). The
kernel has run a search over them (`blocks_ok` in `UnitTabAll.lean`, with the definitions of
`UnitCheck.lean`): the components are fixed one at a time, a branch is given up as soon as the
components fixed so far force `T > 288` (`prune`; that this is right is `T_lower`,
`lt_of_prune`), and a nonuple that is reached with `T ≤ 288` must pass `leafOK` with a
certificate. `search_sound` says what a successful run means, and `leaf_sound` what a
certificate means; the counts are those of the generator (computed):

* 17,304 nonuples are multiples of the prime `μ` above 19 (19 divides the sum of the
  components; `not_isUnit_of_sum`);
* 274,497 are sent to zero by a homomorphism to the whole numbers modulo a prime `q`
  (`not_isUnit_of_homOK`). The certificate is `q` and the image `r` of `t₁`; the images `τ_k` of
  the `t_k` follow from `τ_(k+1) = r·τ_k − τ_(k−1)`, `τ_0 = 2`, and the kernel has checked
  `τ_10 = τ_9`, `1 + τ_1 + … + τ_9 = 0` and that the nonuple goes to zero. That `t_k ↦ τ_k` then
  respects products is proved here for any commutative ring (`tauSeq_mul`, `tauSeq_fold`,
  `phi_mul`); that `q` is a prime is not used;
* 933 are multiples of a whole number `m ≥ 2` (`not_isUnit_of_dvdOff`);
* 1,146 have a norm other than `±1`, which the kernel has computed (`not_isUnit_of_nmf`);
* 4,537 are units that one of the 134 units of the list `reds` makes smaller: `T(x·s) < T(x)`;
* one is `(1, …, 1)`, that is `−1`.

No table of words for the small units is needed, because the second kind of reduction ends
at `−1`: the units of `reds` are standard (`redEntries_ok`), and the induction below does the
rest.

**All units** (`unit_eq`). Induction on `T(u)`. If `T(u) ≤ 288`, pass to the canonical form of
`u`: it is `−1`, or a unit of `reds` makes it smaller. If `T(u) > 288`: if one of the 72
reducing units of the identity lowers `T`, multiply by it (they are products of the `η_k` as
well: `redTab`, `redTab_ok`); otherwise `T(u⁻¹) ≤ 288 < T(u)`, and the induction hypothesis
applies to `u⁻¹`.
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Nineteen.Nine

/-! ### The reduction identity -/

/-- `T (u * s)` under a name of its own. The proofs by linear arithmetic below work with more
than a hundred numbers of this shape, and must tell them apart without unfolding the rule of
multiplication. -/
def TM (u s : R9) : ℤ := T (u * s)

theorem T_mul_eq (u s : R9) : T (u * s) = TM u s := rfl

/-- The product of two values of the trace form: `T u · T y = Σ_d T (u · σ^d y)`. Both sides are
sums of the 81 products of a conjugate of `u²` with a conjugate of `y²` (`tr_sq`). -/
theorem T_mul_T (u y : R9) :
    T u * T y = T (u * y) + T (u * sh y) + T (u * sh (sh y)) + T (u * sh (sh (sh y))) +
      T (u * sh (sh (sh (sh y)))) + T (u * sh (sh (sh (sh (sh y))))) +
      T (u * sh (sh (sh (sh (sh (sh y)))))) + T (u * sh (sh (sh (sh (sh (sh (sh y))))))) +
      T (u * sh (sh (sh (sh (sh (sh (sh (sh y)))))))) := by
  apply intCast_injective
  simp only [Int.cast_add, Int.cast_mul, ← tr_sq, map_mul, sh_nine]
  ring

/-- Moving the conjugations from one pair to the other:
`Σ_j T (u · σ^j s) · T (σ^j v · y) = Σ_d T (s · σ^d v) · T (u · σ^d y)`. Both sides are the sum
of the 729 products `σ^k u² · σ^(k+j) s² · σ^(l+j) v² · σ^l y²` (`tr_sq`). -/
theorem T_shift_sum (u s v y : R9) :
    T (u * s) * T (v * y) +
        T (u * sh s) * T (sh v * y) +
        T (u * sh (sh s)) * T (sh (sh v) * y) +
        T (u * sh (sh (sh s))) * T (sh (sh (sh v)) * y) +
        T (u * sh (sh (sh (sh s)))) * T (sh (sh (sh (sh v))) * y) +
        T (u * sh (sh (sh (sh (sh s))))) * T (sh (sh (sh (sh (sh v)))) * y) +
        T (u * sh (sh (sh (sh (sh (sh s)))))) *
          T (sh (sh (sh (sh (sh (sh v))))) * y) +
        T (u * sh (sh (sh (sh (sh (sh (sh s))))))) *
          T (sh (sh (sh (sh (sh (sh (sh v)))))) * y) +
        T (u * sh (sh (sh (sh (sh (sh (sh (sh s)))))))) *
          T (sh (sh (sh (sh (sh (sh (sh (sh v))))))) * y) =
      T (s * v) * T (u * y) +
        T (s * sh v) * T (u * sh y) +
        T (s * sh (sh v)) * T (u * sh (sh y)) +
        T (s * sh (sh (sh v))) * T (u * sh (sh (sh y))) +
        T (s * sh (sh (sh (sh v)))) * T (u * sh (sh (sh (sh y)))) +
        T (s * sh (sh (sh (sh (sh v))))) * T (u * sh (sh (sh (sh (sh y))))) +
        T (s * sh (sh (sh (sh (sh (sh v)))))) *
          T (u * sh (sh (sh (sh (sh (sh y)))))) +
        T (s * sh (sh (sh (sh (sh (sh (sh v))))))) *
          T (u * sh (sh (sh (sh (sh (sh (sh y))))))) +
        T (s * sh (sh (sh (sh (sh (sh (sh (sh v)))))))) *
          T (u * sh (sh (sh (sh (sh (sh (sh (sh y)))))))) := by
  apply intCast_injective
  simp only [Int.cast_add, Int.cast_mul, ← tr_sq, map_mul, sh_nine]
  ring

/-- **One reducing unit against the multiplier.** For any `s` and `v`, with conjugates
`s_j = σ^j s`, `v_j = σ^j v` and the whole numbers `d_k = T (s · σ^k v) − T v`:

    Σ_j [T (u · s_j) − T u] · T (v_j · y) = Σ_k d_k · T (u · σ^k y).

The conjugates and the nine numbers are parameters, so that for explicit `s` and `v` the three
hypotheses are closed statements, checked by computation. -/
theorem red_generic {s0 s1 s2 s3 s4 s5 s6 s7 s8 v0 v1 v2 v3 v4 v5 v6 v7 v8 : R9}
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 : ℤ}
    (hs : s1 = sh s0 ∧ s2 = sh s1 ∧ s3 = sh s2 ∧ s4 = sh s3 ∧ s5 = sh s4 ∧ s6 = sh s5 ∧
      s7 = sh s6 ∧ s8 = sh s7)
    (hv : v1 = sh v0 ∧ v2 = sh v1 ∧ v3 = sh v2 ∧ v4 = sh v3 ∧ v5 = sh v4 ∧ v6 = sh v5 ∧
      v7 = sh v6 ∧ v8 = sh v7)
    (hd : T (s0 * v0) - T v0 = d0 ∧ T (s0 * v1) - T v0 = d1 ∧ T (s0 * v2) - T v0 = d2 ∧
      T (s0 * v3) - T v0 = d3 ∧ T (s0 * v4) - T v0 = d4 ∧ T (s0 * v5) - T v0 = d5 ∧
      T (s0 * v6) - T v0 = d6 ∧ T (s0 * v7) - T v0 = d7 ∧ T (s0 * v8) - T v0 = d8) (u y : R9) :
    (T (u * s0) - T u) * T (v0 * y) + (T (u * s1) - T u) * T (v1 * y) +
        (T (u * s2) - T u) * T (v2 * y) + (T (u * s3) - T u) * T (v3 * y) +
        (T (u * s4) - T u) * T (v4 * y) + (T (u * s5) - T u) * T (v5 * y) +
        (T (u * s6) - T u) * T (v6 * y) + (T (u * s7) - T u) * T (v7 * y) +
        (T (u * s8) - T u) * T (v8 * y) =
      d0 * T (u * y) + d1 * T (u * sh y) + d2 * T (u * sh (sh y)) +
        d3 * T (u * sh (sh (sh y))) + d4 * T (u * sh (sh (sh (sh y)))) +
        d5 * T (u * sh (sh (sh (sh (sh y))))) + d6 * T (u * sh (sh (sh (sh (sh (sh y)))))) +
        d7 * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) +
        d8 * T (u * sh (sh (sh (sh (sh (sh (sh (sh y)))))))) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hd
  have h1 := T_shift_sum u s0 v0 y
  have h2 := T_mul_T y v0
  have h3 := T_mul_T u y
  simp only [mul_comm y] at h2
  simp only [T_mul_eq] at h1 h2 h3 ⊢
  linear_combination h1 + T u * h2 - T v0 * h3

/-- The first reducing unit `s1 = ⟨0, 0, -1, -2, 0, -1, -2, -1, -2⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s1 * sh^d v) - T v`, `d = 0, …, 8`. -/
theorem red_aux1 (u y : R9) :
    (T (u * ⟨0, 0, -1, -2, 0, -1, -2, -1, -2⟩) - T u) *
          T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
      (T (u * ⟨-2, 0, 0, -1, -2, 0, -1, -2, -1⟩) - T u) *
          T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
      (T (u * ⟨-1, -2, 0, 0, -1, -2, 0, -1, -2⟩) - T u) *
          T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
      (T (u * ⟨-2, -1, -2, 0, 0, -1, -2, 0, -1⟩) - T u) *
          T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
      (T (u * ⟨-1, -2, -1, -2, 0, 0, -1, -2, 0⟩) - T u) *
          T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
      (T (u * ⟨0, -1, -2, -1, -2, 0, 0, -1, -2⟩) - T u) *
          T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
      (T (u * ⟨-2, 0, -1, -2, -1, -2, 0, 0, -1⟩) - T u) *
          T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
      (T (u * ⟨-1, -2, 0, -1, -2, -1, -2, 0, 0⟩) - T u) *
          T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
      (T (u * ⟨0, -1, -2, 0, -1, -2, -1, -2, 0⟩) - T u) *
          T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y) =
      9647920643 * T (u * y) +
      (-74543308) * T (u * sh y) +
      245383461 * T (u * sh (sh y)) +
      170807321 * T (u * sh (sh (sh y))) +
      22127457 * T (u * sh (sh (sh (sh y)))) +
      (-76106495) * T (u * sh (sh (sh (sh (sh y))))) +
      (-22604642) * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      (-70338209) * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) +
      (-59430252) * T (u * sh (sh (sh (sh (sh (sh (sh (sh y)))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The second reducing unit `s2 = ⟨-1, -1, -3, -6, -2, -5, -6, -4, -7⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s2 * sh^d v) - T v`, `d = 0, …, 8`. -/
theorem red_aux2 (u y : R9) :
    (T (u * ⟨-1, -1, -3, -6, -2, -5, -6, -4, -7⟩) - T u) *
          T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
      (T (u * ⟨-7, -1, -1, -3, -6, -2, -5, -6, -4⟩) - T u) *
          T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
      (T (u * ⟨-4, -7, -1, -1, -3, -6, -2, -5, -6⟩) - T u) *
          T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
      (T (u * ⟨-6, -4, -7, -1, -1, -3, -6, -2, -5⟩) - T u) *
          T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
      (T (u * ⟨-5, -6, -4, -7, -1, -1, -3, -6, -2⟩) - T u) *
          T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
      (T (u * ⟨-2, -5, -6, -4, -7, -1, -1, -3, -6⟩) - T u) *
          T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
      (T (u * ⟨-6, -2, -5, -6, -4, -7, -1, -1, -3⟩) - T u) *
          T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
      (T (u * ⟨-3, -6, -2, -5, -6, -4, -7, -1, -1⟩) - T u) *
          T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
      (T (u * ⟨-1, -3, -6, -2, -5, -6, -4, -7, -1⟩) - T u) *
          T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y) =
      77341192451 * T (u * y) +
      205846596 * T (u * sh y) +
      (-10276029) * T (u * sh (sh y)) +
      359711066 * T (u * sh (sh (sh y))) +
      (-37259221) * T (u * sh (sh (sh (sh y)))) +
      (-84356079) * T (u * sh (sh (sh (sh (sh y))))) +
      (-78257649) * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      (-69457875) * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) +
      (-47956924) * T (u * sh (sh (sh (sh (sh (sh (sh (sh y)))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The third reducing unit `s3 = ⟨-1, -1, -3, -7, -2, -5, -6, -4, -7⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s3 * sh^d v) - T v`, `d = 0, …, 8`. -/
theorem red_aux3 (u y : R9) :
    (T (u * ⟨-1, -1, -3, -7, -2, -5, -6, -4, -7⟩) - T u) *
          T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
      (T (u * ⟨-7, -1, -1, -3, -7, -2, -5, -6, -4⟩) - T u) *
          T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
      (T (u * ⟨-4, -7, -1, -1, -3, -7, -2, -5, -6⟩) - T u) *
          T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
      (T (u * ⟨-6, -4, -7, -1, -1, -3, -7, -2, -5⟩) - T u) *
          T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
      (T (u * ⟨-5, -6, -4, -7, -1, -1, -3, -7, -2⟩) - T u) *
          T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
      (T (u * ⟨-2, -5, -6, -4, -7, -1, -1, -3, -7⟩) - T u) *
          T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
      (T (u * ⟨-7, -2, -5, -6, -4, -7, -1, -1, -3⟩) - T u) *
          T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
      (T (u * ⟨-3, -7, -2, -5, -6, -4, -7, -1, -1⟩) - T u) *
          T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
      (T (u * ⟨-1, -3, -7, -2, -5, -6, -4, -7, -1⟩) - T u) *
          T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y) =
      86674828618 * T (u * y) +
      71181736 * T (u * sh y) +
      (-50658481) * T (u * sh (sh y)) +
      (-72973335) * T (u * sh (sh (sh y))) +
      42018978 * T (u * sh (sh (sh (sh y)))) +
      (-78316629) * T (u * sh (sh (sh (sh (sh y))))) +
      148208705 * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      (-74273220) * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) +
      (-69973216) * T (u * sh (sh (sh (sh (sh (sh (sh (sh y)))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The fourth reducing unit `s4 = ⟨0, -1, -3, -8, -2, -6, -7, -4, -8⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s4 * sh^d v) - T v`, `d = 0, …, 8`. -/
theorem red_aux4 (u y : R9) :
    (T (u * ⟨0, -1, -3, -8, -2, -6, -7, -4, -8⟩) - T u) *
          T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
      (T (u * ⟨-8, 0, -1, -3, -8, -2, -6, -7, -4⟩) - T u) *
          T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
      (T (u * ⟨-4, -8, 0, -1, -3, -8, -2, -6, -7⟩) - T u) *
          T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
      (T (u * ⟨-7, -4, -8, 0, -1, -3, -8, -2, -6⟩) - T u) *
          T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
      (T (u * ⟨-6, -7, -4, -8, 0, -1, -3, -8, -2⟩) - T u) *
          T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
      (T (u * ⟨-2, -6, -7, -4, -8, 0, -1, -3, -8⟩) - T u) *
          T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
      (T (u * ⟨-8, -2, -6, -7, -4, -8, 0, -1, -3⟩) - T u) *
          T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
      (T (u * ⟨-3, -8, -2, -6, -7, -4, -8, 0, -1⟩) - T u) *
          T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
      (T (u * ⟨-1, -3, -8, -2, -6, -7, -4, -8, 0⟩) - T u) *
          T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y) =
      134335768868 * T (u * y) +
      45386338 * T (u * sh y) +
      (-74452400) * T (u * sh (sh y)) +
      (-32534144) * T (u * sh (sh (sh y))) +
      (-34497642) * T (u * sh (sh (sh (sh y)))) +
      (-83720353) * T (u * sh (sh (sh (sh (sh y))))) +
      (-25681832) * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      337406648 * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) +
      (-77182339) * T (u * sh (sh (sh (sh (sh (sh (sh (sh y)))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The fifth reducing unit `s5 = ⟨0, 0, -2, -5, -1, -4, -5, -3, -6⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s5 * sh^d v) - T v`, `d = 0, …, 8`. -/
theorem red_aux5 (u y : R9) :
    (T (u * ⟨0, 0, -2, -5, -1, -4, -5, -3, -6⟩) - T u) *
          T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
      (T (u * ⟨-6, 0, 0, -2, -5, -1, -4, -5, -3⟩) - T u) *
          T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
      (T (u * ⟨-3, -6, 0, 0, -2, -5, -1, -4, -5⟩) - T u) *
          T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
      (T (u * ⟨-5, -3, -6, 0, 0, -2, -5, -1, -4⟩) - T u) *
          T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
      (T (u * ⟨-4, -5, -3, -6, 0, 0, -2, -5, -1⟩) - T u) *
          T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
      (T (u * ⟨-1, -4, -5, -3, -6, 0, 0, -2, -5⟩) - T u) *
          T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
      (T (u * ⟨-5, -1, -4, -5, -3, -6, 0, 0, -2⟩) - T u) *
          T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
      (T (u * ⟨-2, -5, -1, -4, -5, -3, -6, 0, 0⟩) - T u) *
          T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
      (T (u * ⟨0, -2, -5, -1, -4, -5, -3, -6, 0⟩) - T u) *
          T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y) =
      72271583299 * T (u * y) +
      (-24752610) * T (u * sh y) +
      (-85489245) * T (u * sh (sh y)) +
      54457288 * T (u * sh (sh (sh y))) +
      177665733 * T (u * sh (sh (sh (sh y)))) +
      (-20931957) * T (u * sh (sh (sh (sh (sh y))))) +
      (-43382243) * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      91298725 * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) +
      (-76141378) * T (u * sh (sh (sh (sh (sh (sh (sh (sh y)))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The sixth reducing unit `s6 = ⟨0, 0, -1, -4, -1, -3, -3, -2, -4⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s6 * sh^d v) - T v`, `d = 0, …, 8`. -/
theorem red_aux6 (u y : R9) :
    (T (u * ⟨0, 0, -1, -4, -1, -3, -3, -2, -4⟩) - T u) *
          T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
      (T (u * ⟨-4, 0, 0, -1, -4, -1, -3, -3, -2⟩) - T u) *
          T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
      (T (u * ⟨-2, -4, 0, 0, -1, -4, -1, -3, -3⟩) - T u) *
          T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
      (T (u * ⟨-3, -2, -4, 0, 0, -1, -4, -1, -3⟩) - T u) *
          T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
      (T (u * ⟨-3, -3, -2, -4, 0, 0, -1, -4, -1⟩) - T u) *
          T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
      (T (u * ⟨-1, -3, -3, -2, -4, 0, 0, -1, -4⟩) - T u) *
          T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
      (T (u * ⟨-4, -1, -3, -3, -2, -4, 0, 0, -1⟩) - T u) *
          T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
      (T (u * ⟨-1, -4, -1, -3, -3, -2, -4, 0, 0⟩) - T u) *
          T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
      (T (u * ⟨0, -1, -4, -1, -3, -3, -2, -4, 0⟩) - T u) *
          T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y) =
      34744233409 * T (u * y) +
      (-41941956) * T (u * sh y) +
      (-76782978) * T (u * sh (sh y)) +
      385048540 * T (u * sh (sh (sh y))) +
      (-16145903) * T (u * sh (sh (sh (sh y)))) +
      (-74196964) * T (u * sh (sh (sh (sh (sh y))))) +
      109756913 * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      (-82086315) * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) +
      (-20087358) * T (u * sh (sh (sh (sh (sh (sh (sh (sh y)))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The seventh reducing unit `s7 = ⟨0, -1, -3, -7, -2, -5, -6, -4, -7⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s7 * sh^d v) - T v`, `d = 0, …, 8`. -/
theorem red_aux7 (u y : R9) :
    (T (u * ⟨0, -1, -3, -7, -2, -5, -6, -4, -7⟩) - T u) *
          T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
      (T (u * ⟨-7, 0, -1, -3, -7, -2, -5, -6, -4⟩) - T u) *
          T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
      (T (u * ⟨-4, -7, 0, -1, -3, -7, -2, -5, -6⟩) - T u) *
          T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
      (T (u * ⟨-6, -4, -7, 0, -1, -3, -7, -2, -5⟩) - T u) *
          T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
      (T (u * ⟨-5, -6, -4, -7, 0, -1, -3, -7, -2⟩) - T u) *
          T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
      (T (u * ⟨-2, -5, -6, -4, -7, 0, -1, -3, -7⟩) - T u) *
          T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
      (T (u * ⟨-7, -2, -5, -6, -4, -7, 0, -1, -3⟩) - T u) *
          T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
      (T (u * ⟨-3, -7, -2, -5, -6, -4, -7, 0, -1⟩) - T u) *
          T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
      (T (u * ⟨-1, -3, -7, -2, -5, -6, -4, -7, 0⟩) - T u) *
          T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y) =
      97305171473 * T (u * y) +
      (-52812469) * T (u * sh y) +
      (-30173475) * T (u * sh (sh y)) +
      (-5454551) * T (u * sh (sh (sh y))) +
      (-70886789) * T (u * sh (sh (sh (sh y)))) +
      79878629 * T (u * sh (sh (sh (sh (sh y))))) +
      (-84824410) * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      (-22679362) * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) +
      27399242 * T (u * sh (sh (sh (sh (sh (sh (sh (sh y)))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- The eighth reducing unit `s8 = ⟨0, 0, 2, 6, 1, 4, 5, 3, 6⟩` and its conjugates,
against the conjugates of the multiplier: the coefficients on the right are
`T (s8 * sh^d v) - T v`, `d = 0, …, 8`. -/
theorem red_aux8 (u y : R9) :
    (T (u * ⟨0, 0, 2, 6, 1, 4, 5, 3, 6⟩) - T u) *
          T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
      (T (u * ⟨6, 0, 0, 2, 6, 1, 4, 5, 3⟩) - T u) *
          T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
      (T (u * ⟨3, 6, 0, 0, 2, 6, 1, 4, 5⟩) - T u) *
          T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
      (T (u * ⟨5, 3, 6, 0, 0, 2, 6, 1, 4⟩) - T u) *
          T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
      (T (u * ⟨4, 5, 3, 6, 0, 0, 2, 6, 1⟩) - T u) *
          T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
      (T (u * ⟨1, 4, 5, 3, 6, 0, 0, 2, 6⟩) - T u) *
          T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
      (T (u * ⟨6, 1, 4, 5, 3, 6, 0, 0, 2⟩) - T u) *
          T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
      (T (u * ⟨2, 6, 1, 4, 5, 3, 6, 0, 0⟩) - T u) *
          T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
      (T (u * ⟨0, 2, 6, 1, 4, 5, 3, 6, 0⟩) - T u) *
          T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y) =
      81303321870 * T (u * y) +
      (-75149490) * T (u * sh y) +
      145017133 * T (u * sh (sh y)) +
      (-53555743) * T (u * sh (sh (sh y))) +
      (-81645020) * T (u * sh (sh (sh (sh y)))) +
      (-43239579) * T (u * sh (sh (sh (sh (sh y))))) +
      (-49406827) * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      (-51406900) * T (u * sh (sh (sh (sh (sh (sh (sh y))))))) +
      89593620 * T (u * sh (sh (sh (sh (sh (sh (sh (sh y)))))))) :=
  red_generic (by decide +kernel) (by decide +kernel) (by decide +kernel) u y

/-- **The reduction identity**, with multiplier `1591183426028687`: an identity between integer
polynomials in the eighteen components of `u` and `y`. The 72 nonuples multiplied with `u` are
the eight reducing units and their conjugates (`redTab_shifts`); the nine nonuples multiplied
with `y` are the conjugates of the multiplier
`v = ⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩`. The term `A₇ · T (u · σ⁷ y)`
is absent because `A₇ = 0`. -/
theorem reduction_identity (u y : R9) :
    171490262673 * (T u * T y) +
      413 * ((T (u * ⟨0, 0, -1, -2, 0, -1, -2, -1, -2⟩) - T u) *
            T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
        (T (u * ⟨-2, 0, 0, -1, -2, 0, -1, -2, -1⟩) - T u) *
            T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
        (T (u * ⟨-1, -2, 0, 0, -1, -2, 0, -1, -2⟩) - T u) *
            T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
        (T (u * ⟨-2, -1, -2, 0, 0, -1, -2, 0, -1⟩) - T u) *
            T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
        (T (u * ⟨-1, -2, -1, -2, 0, 0, -1, -2, 0⟩) - T u) *
            T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
        (T (u * ⟨0, -1, -2, -1, -2, 0, 0, -1, -2⟩) - T u) *
            T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
        (T (u * ⟨-2, 0, -1, -2, -1, -2, 0, 0, -1⟩) - T u) *
            T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
        (T (u * ⟨-1, -2, 0, -1, -2, -1, -2, 0, 0⟩) - T u) *
            T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
        (T (u * ⟨0, -1, -2, 0, -1, -2, -1, -2, 0⟩) - T u) *
            T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y)) +
      490 * ((T (u * ⟨-1, -1, -3, -6, -2, -5, -6, -4, -7⟩) - T u) *
            T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
        (T (u * ⟨-7, -1, -1, -3, -6, -2, -5, -6, -4⟩) - T u) *
            T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
        (T (u * ⟨-4, -7, -1, -1, -3, -6, -2, -5, -6⟩) - T u) *
            T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
        (T (u * ⟨-6, -4, -7, -1, -1, -3, -6, -2, -5⟩) - T u) *
            T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
        (T (u * ⟨-5, -6, -4, -7, -1, -1, -3, -6, -2⟩) - T u) *
            T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
        (T (u * ⟨-2, -5, -6, -4, -7, -1, -1, -3, -6⟩) - T u) *
            T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
        (T (u * ⟨-6, -2, -5, -6, -4, -7, -1, -1, -3⟩) - T u) *
            T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
        (T (u * ⟨-3, -6, -2, -5, -6, -4, -7, -1, -1⟩) - T u) *
            T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
        (T (u * ⟨-1, -3, -6, -2, -5, -6, -4, -7, -1⟩) - T u) *
            T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y)) +
      4573 * ((T (u * ⟨-1, -1, -3, -7, -2, -5, -6, -4, -7⟩) - T u) *
            T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
        (T (u * ⟨-7, -1, -1, -3, -7, -2, -5, -6, -4⟩) - T u) *
            T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
        (T (u * ⟨-4, -7, -1, -1, -3, -7, -2, -5, -6⟩) - T u) *
            T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
        (T (u * ⟨-6, -4, -7, -1, -1, -3, -7, -2, -5⟩) - T u) *
            T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
        (T (u * ⟨-5, -6, -4, -7, -1, -1, -3, -7, -2⟩) - T u) *
            T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
        (T (u * ⟨-2, -5, -6, -4, -7, -1, -1, -3, -7⟩) - T u) *
            T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
        (T (u * ⟨-7, -2, -5, -6, -4, -7, -1, -1, -3⟩) - T u) *
            T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
        (T (u * ⟨-3, -7, -2, -5, -6, -4, -7, -1, -1⟩) - T u) *
            T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
        (T (u * ⟨-1, -3, -7, -2, -5, -6, -4, -7, -1⟩) - T u) *
            T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y)) +
      1003 * ((T (u * ⟨0, -1, -3, -8, -2, -6, -7, -4, -8⟩) - T u) *
            T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
        (T (u * ⟨-8, 0, -1, -3, -8, -2, -6, -7, -4⟩) - T u) *
            T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
        (T (u * ⟨-4, -8, 0, -1, -3, -8, -2, -6, -7⟩) - T u) *
            T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
        (T (u * ⟨-7, -4, -8, 0, -1, -3, -8, -2, -6⟩) - T u) *
            T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
        (T (u * ⟨-6, -7, -4, -8, 0, -1, -3, -8, -2⟩) - T u) *
            T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
        (T (u * ⟨-2, -6, -7, -4, -8, 0, -1, -3, -8⟩) - T u) *
            T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
        (T (u * ⟨-8, -2, -6, -7, -4, -8, 0, -1, -3⟩) - T u) *
            T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
        (T (u * ⟨-3, -8, -2, -6, -7, -4, -8, 0, -1⟩) - T u) *
            T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
        (T (u * ⟨-1, -3, -8, -2, -6, -7, -4, -8, 0⟩) - T u) *
            T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y)) +
      2109 * ((T (u * ⟨0, 0, -2, -5, -1, -4, -5, -3, -6⟩) - T u) *
            T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
        (T (u * ⟨-6, 0, 0, -2, -5, -1, -4, -5, -3⟩) - T u) *
            T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
        (T (u * ⟨-3, -6, 0, 0, -2, -5, -1, -4, -5⟩) - T u) *
            T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
        (T (u * ⟨-5, -3, -6, 0, 0, -2, -5, -1, -4⟩) - T u) *
            T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
        (T (u * ⟨-4, -5, -3, -6, 0, 0, -2, -5, -1⟩) - T u) *
            T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
        (T (u * ⟨-1, -4, -5, -3, -6, 0, 0, -2, -5⟩) - T u) *
            T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
        (T (u * ⟨-5, -1, -4, -5, -3, -6, 0, 0, -2⟩) - T u) *
            T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
        (T (u * ⟨-2, -5, -1, -4, -5, -3, -6, 0, 0⟩) - T u) *
            T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
        (T (u * ⟨0, -2, -5, -1, -4, -5, -3, -6, 0⟩) - T u) *
            T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y)) +
      59 * ((T (u * ⟨0, 0, -1, -4, -1, -3, -3, -2, -4⟩) - T u) *
            T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
        (T (u * ⟨-4, 0, 0, -1, -4, -1, -3, -3, -2⟩) - T u) *
            T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
        (T (u * ⟨-2, -4, 0, 0, -1, -4, -1, -3, -3⟩) - T u) *
            T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
        (T (u * ⟨-3, -2, -4, 0, 0, -1, -4, -1, -3⟩) - T u) *
            T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
        (T (u * ⟨-3, -3, -2, -4, 0, 0, -1, -4, -1⟩) - T u) *
            T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
        (T (u * ⟨-1, -3, -3, -2, -4, 0, 0, -1, -4⟩) - T u) *
            T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
        (T (u * ⟨-4, -1, -3, -3, -2, -4, 0, 0, -1⟩) - T u) *
            T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
        (T (u * ⟨-1, -4, -1, -3, -3, -2, -4, 0, 0⟩) - T u) *
            T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
        (T (u * ⟨0, -1, -4, -1, -3, -3, -2, -4, 0⟩) - T u) *
            T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y)) +
      6465 * ((T (u * ⟨0, -1, -3, -7, -2, -5, -6, -4, -7⟩) - T u) *
            T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
        (T (u * ⟨-7, 0, -1, -3, -7, -2, -5, -6, -4⟩) - T u) *
            T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
        (T (u * ⟨-4, -7, 0, -1, -3, -7, -2, -5, -6⟩) - T u) *
            T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
        (T (u * ⟨-6, -4, -7, 0, -1, -3, -7, -2, -5⟩) - T u) *
            T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
        (T (u * ⟨-5, -6, -4, -7, 0, -1, -3, -7, -2⟩) - T u) *
            T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
        (T (u * ⟨-2, -5, -6, -4, -7, 0, -1, -3, -7⟩) - T u) *
            T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
        (T (u * ⟨-7, -2, -5, -6, -4, -7, 0, -1, -3⟩) - T u) *
            T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
        (T (u * ⟨-3, -7, -2, -5, -6, -4, -7, 0, -1⟩) - T u) *
            T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
        (T (u * ⟨-1, -3, -7, -2, -5, -6, -4, -7, 0⟩) - T u) *
            T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y)) +
      2884 * ((T (u * ⟨0, 0, 2, 6, 1, 4, 5, 3, 6⟩) - T u) *
            T (⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ * y) +
        (T (u * ⟨6, 0, 0, 2, 6, 1, 4, 5, 3⟩) - T u) *
            T (⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ * y) +
        (T (u * ⟨3, 6, 0, 0, 2, 6, 1, 4, 5⟩) - T u) *
            T (⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ * y) +
        (T (u * ⟨5, 3, 6, 0, 0, 2, 6, 1, 4⟩) - T u) *
            T (⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ * y) +
        (T (u * ⟨4, 5, 3, 6, 0, 0, 2, 6, 1⟩) - T u) *
            T (⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ * y) +
        (T (u * ⟨1, 4, 5, 3, 6, 0, 0, 2, 6⟩) - T u) *
            T (⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ * y) +
        (T (u * ⟨6, 1, 4, 5, 3, 6, 0, 0, 2⟩) - T u) *
            T (⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ * y) +
        (T (u * ⟨2, 6, 1, 4, 5, 3, 6, 0, 0⟩) - T u) *
            T (⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ * y) +
        (T (u * ⟨0, 2, 6, 1, 4, 5, 3, 6, 0⟩) - T u) *
            T (⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ * y)) +
      236286888 * T (u * sh y) +
      207730667 * T (u * sh (sh y)) +
      196849576 * T (u * sh (sh (sh y))) +
      79370353 * T (u * sh (sh (sh (sh y)))) +
      200384488 * T (u * sh (sh (sh (sh (sh y))))) +
      88764352 * T (u * sh (sh (sh (sh (sh (sh y)))))) +
      197947662 * T (u * sh (sh (sh (sh (sh (sh (sh (sh y)))))))) =
      1591183426028687 * T (u * y) := by
  have h0 := T_mul_T u y
  have h1 := red_aux1 u y
  have h2 := red_aux2 u y
  have h3 := red_aux3 u y
  have h4 := red_aux4 u y
  have h5 := red_aux5 u y
  have h6 := red_aux6 u y
  have h7 := red_aux7 u y
  have h8 := red_aux8 u y
  simp only [T_mul_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  linear_combination 171490262673 * h0 + 413 * h1 + 490 * h2 + 4573 * h3 + 1003 * h4 + 2109 * h5
    + 59 * h6 + 6465 * h7 + 2884 * h8

/-! ### The eight units and the words in them

The nonuples `η2, …, η9`, their inverses `η2i, …, η9i`, the lines `Entry` of a table and the
check `entryOK` of a line are defined in `UnitCheck.lean`, without Mathlib. Here they become
elements of the group of numbers with an inverse. -/

theorem η2_eq : η2 = t1 := by decide
theorem η3_eq : η3 = 1 + t2 := by decide
theorem η4_eq : η4 = t1 + t3 := by decide
theorem η5_eq : η5 = 1 + t2 + t4 := by decide
theorem η6_eq : η6 = t1 + t3 + t5 := by decide
theorem η7_eq : η7 = 1 + t2 + t4 + t6 := by decide
theorem η8_eq : η8 = t1 + t3 + t5 + t7 := by decide
theorem η9_eq : η9 = 1 + t2 + t4 + t6 + t8 := by decide

/-- The unit `η₂`. -/
def H2 : R9ˣ := ⟨η2, η2i, by decide, by decide⟩
/-- The unit `η₃`. -/
def H3 : R9ˣ := ⟨η3, η3i, by decide, by decide⟩
/-- The unit `η₄`. -/
def H4 : R9ˣ := ⟨η4, η4i, by decide, by decide⟩
/-- The unit `η₅`. -/
def H5 : R9ˣ := ⟨η5, η5i, by decide, by decide⟩
/-- The unit `η₆`. -/
def H6 : R9ˣ := ⟨η6, η6i, by decide, by decide⟩
/-- The unit `η₇`. -/
def H7 : R9ˣ := ⟨η7, η7i, by decide, by decide⟩
/-- The unit `η₈`. -/
def H8 : R9ˣ := ⟨η8, η8i, by decide, by decide⟩
/-- The unit `η₉`. -/
def H9 : R9ˣ := ⟨η9, η9i, by decide, by decide⟩

@[simp] theorem val_H2 : (H2 : R9) = η2 := rfl
@[simp] theorem val_H3 : (H3 : R9) = η3 := rfl
@[simp] theorem val_H4 : (H4 : R9) = η4 := rfl
@[simp] theorem val_H5 : (H5 : R9) = η5 := rfl
@[simp] theorem val_H6 : (H6 : R9) = η6 := rfl
@[simp] theorem val_H7 : (H7 : R9) = η7 := rfl
@[simp] theorem val_H8 : (H8 : R9) = η8 := rfl
@[simp] theorem val_H9 : (H9 : R9) = η9 := rfl
theorem val_H2_inv : ((H2⁻¹ : R9ˣ) : R9) = η2i := rfl
theorem val_H3_inv : ((H3⁻¹ : R9ˣ) : R9) = η3i := rfl
theorem val_H4_inv : ((H4⁻¹ : R9ˣ) : R9) = η4i := rfl
theorem val_H5_inv : ((H5⁻¹ : R9ˣ) : R9) = η5i := rfl
theorem val_H6_inv : ((H6⁻¹ : R9ˣ) : R9) = η6i := rfl
theorem val_H7_inv : ((H7⁻¹ : R9ˣ) : R9) = η7i := rfl
theorem val_H8_inv : ((H8⁻¹ : R9ˣ) : R9) = η8i := rfl
theorem val_H9_inv : ((H9⁻¹ : R9ˣ) : R9) = η9i := rfl

/-- A unit of the form `± η₂^a₂ · η₃^a₃ · η₄^a₄ · η₅^a₅ · η₆^a₆ · η₇^a₇ · η₈^a₈ · η₉^a₉`. -/
def IsStd (u : R9ˣ) : Prop :=
  ∃ (ε : R9ˣ) (a2 a3 a4 a5 a6 a7 a8 a9 : ℤ),
    (ε = 1 ∨ ε = -1) ∧
      u = ε * H2 ^ a2 * H3 ^ a3 * H4 ^ a4 * H5 ^ a5 * H6 ^ a6 * H7 ^ a7 * H8 ^ a8 * H9 ^ a9

theorem isStd_one : IsStd 1 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, Or.inl rfl, by simp⟩

theorem isStd_neg_one : IsStd (-1) := ⟨-1, 0, 0, 0, 0, 0, 0, 0, 0, Or.inr rfl, by simp⟩

theorem sign_mul_sign {ε ε' : R9ˣ} (h : ε = 1 ∨ ε = -1) (h' : ε' = 1 ∨ ε' = -1) :
    ε * ε' = 1 ∨ ε * ε' = -1 := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

/-- Multiplying two words, in any commutative group. -/
theorem word_mul_word {G : Type*} [CommGroup G] (ε ε' g2 g3 g4 g5 g6 g7 g8 g9 : G)
    (a2 a3 a4 a5 a6 a7 a8 a9 b2 b3 b4 b5 b6 b7 b8 b9 : ℤ) :
    ε * g2 ^ a2 * g3 ^ a3 * g4 ^ a4 * g5 ^ a5 * g6 ^ a6 * g7 ^ a7 * g8 ^ a8 * g9 ^ a9 *
        (ε' * g2 ^ b2 * g3 ^ b3 * g4 ^ b4 * g5 ^ b5 * g6 ^ b6 * g7 ^ b7 * g8 ^ b8 * g9 ^ b9) =
      ε * ε' * g2 ^ (a2 + b2) * g3 ^ (a3 + b3) * g4 ^ (a4 + b4) * g5 ^ (a5 + b5) *
        g6 ^ (a6 + b6) * g7 ^ (a7 + b7) * g8 ^ (a8 + b8) * g9 ^ (a9 + b9) := by
  simp only [zpow_add]
  ac_rfl

/-- The inverse of a word, in any commutative group. -/
theorem word_inv {G : Type*} [CommGroup G] (ε g2 g3 g4 g5 g6 g7 g8 g9 : G)
    (a2 a3 a4 a5 a6 a7 a8 a9 : ℤ) :
    (ε * g2 ^ a2 * g3 ^ a3 * g4 ^ a4 * g5 ^ a5 * g6 ^ a6 * g7 ^ a7 * g8 ^ a8 * g9 ^ a9)⁻¹ =
      ε⁻¹ * g2 ^ (-a2) * g3 ^ (-a3) * g4 ^ (-a4) * g5 ^ (-a5) * g6 ^ (-a6) * g7 ^ (-a7) *
        g8 ^ (-a8) * g9 ^ (-a9) := by
  simp only [mul_inv, zpow_neg]

theorem isStd_mul {u v : R9ˣ} (hu : IsStd u) (hv : IsStd v) : IsStd (u * v) := by
  obtain ⟨ε, a2, a3, a4, a5, a6, a7, a8, a9, hε, hu⟩ := hu
  obtain ⟨ε', b2, b3, b4, b5, b6, b7, b8, b9, hε', hv⟩ := hv
  refine ⟨ε * ε', a2 + b2, a3 + b3, a4 + b4, a5 + b5, a6 + b6, a7 + b7, a8 + b8, a9 + b9,
    sign_mul_sign hε hε', ?_⟩
  rw [hu, hv, word_mul_word]

theorem isStd_inv {u : R9ˣ} (hu : IsStd u) : IsStd u⁻¹ := by
  obtain ⟨ε, a2, a3, a4, a5, a6, a7, a8, a9, hε, rfl⟩ := hu
  have hεε : ε⁻¹ = ε := by
    rcases hε with rfl | rfl <;> simp
  refine ⟨ε, -a2, -a3, -a4, -a5, -a6, -a7, -a8, -a9, hε, ?_⟩
  rw [word_inv, hεε]

theorem isStd_neg {u : R9ˣ} (hu : IsStd u) : IsStd (-u) := by
  have h := isStd_mul isStd_neg_one hu
  rwa [neg_one_mul] at h

theorem isStd_pow {u : R9ˣ} (hu : IsStd u) (n : ℕ) : IsStd (u ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isStd_one
  | succ n ih => rw [pow_succ]; exact isStd_mul ih hu

theorem isStd_zpow {u : R9ˣ} (hu : IsStd u) (n : ℤ) : IsStd (u ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact isStd_pow hu m
  · rw [zpow_neg, zpow_natCast]; exact isStd_inv (isStd_pow hu m)

set_option maxRecDepth 8000 in
/-- The word with sign `−1` (if `neg`) or `1` and the eight exponents, as a unit. -/
def stdUnit (neg : Bool) (a2 a3 a4 a5 a6 a7 a8 a9 : ℤ) : R9ˣ :=
  (if neg then -1 else 1) * H2 ^ a2 * H3 ^ a3 * H4 ^ a4 * H5 ^ a5 * H6 ^ a6 * H7 ^ a7 * H8 ^ a8 *
    H9 ^ a9

theorem isStd_stdUnit (neg : Bool) (a2 a3 a4 a5 a6 a7 a8 a9 : ℤ) :
    IsStd (stdUnit neg a2 a3 a4 a5 a6 a7 a8 a9) :=
  ⟨if neg then -1 else 1, a2, a3, a4, a5, a6, a7, a8, a9, by cases neg <;> simp, rfl⟩

/-- The power by repeated multiplication of `UnitCheck.lean` is the power. -/
theorem npw_eq (g : R9) (n : ℕ) : npw g n = g ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ, ← ih]; rfl

theorem val_zpow (g : R9ˣ) (n : ℤ) :
    ((g ^ n : R9ˣ) : R9) = zpw (g : R9) ((g⁻¹ : R9ˣ) : R9) n := by
  unfold zpw
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Int.toNat_natCast, npw_eq]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, neg_neg, Int.toNat_natCast,
      npw_eq]

/-- The value of a word, in the form that `UnitCheck.lean` computes. -/
theorem val_stdUnit_aux (neg : Bool) (a2 a3 a4 a5 a6 a7 a8 a9 : ℤ) :
    ((stdUnit neg a2 a3 a4 a5 a6 a7 a8 a9 : R9ˣ) : R9) =
      (if neg then -1 else 1) * zpw η2 η2i a2 * zpw η3 η3i a3 * zpw η4 η4i a4 * zpw η5 η5i a5 *
        zpw η6 η6i a6 * zpw η7 η7i a7 * zpw η8 η8i a8 * zpw η9 η9i a9 := by
  have hs : (((if neg then -1 else 1 : R9ˣ) : R9ˣ) : R9) = if neg then -1 else 1 := by
    cases neg <;> simp
  simp only [stdUnit, Units.val_mul, val_zpow, hs, val_H2, val_H3, val_H4, val_H5, val_H6,
    val_H7, val_H8, val_H9, val_H2_inv, val_H3_inv, val_H4_inv, val_H5_inv, val_H6_inv,
    val_H7_inv, val_H8_inv, val_H9_inv]

/-- The value of the word of a line of a table. -/
theorem val_stdUnit (e : Entry) :
    ((stdUnit e.neg e.a2 e.a3 e.a4 e.a5 e.a6 e.a7 e.a8 e.a9 : R9ˣ) : R9) =
      if e.neg then -(word e) else word e := by
  rw [val_stdUnit_aux]
  unfold word
  cases e.neg
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  · simp only [↓reduceIte, neg_mul, one_mul]

/-- **A correct line of a table is a standard unit.** -/
theorem exists_isStd_of_entryOK {e : Entry} (h : entryOK e = true) :
    ∃ u : R9ˣ, IsStd u ∧ (u : R9) = e.x := by
  refine ⟨stdUnit e.neg e.a2 e.a3 e.a4 e.a5 e.a6 e.a7 e.a8 e.a9,
    isStd_stdUnit _ _ _ _ _ _ _ _ _, ?_⟩
  rw [val_stdUnit]
  exact beq_iff_eq.mp h

theorem entryOK_of_mem : ∀ {l : List Entry}, entriesOK l = true → ∀ e ∈ l, entryOK e = true
  | [], _, e, he => absurd he List.not_mem_nil
  | a :: l, h, e, he => by
    rw [entriesOK, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he'
    · exact h.1
    · exact entryOK_of_mem h.2 e he'

/-! ### The conjugate of a standard unit is standard -/

/-- The conjugation on the group of units. -/
def shU : R9ˣ →* R9ˣ := Units.map (sh : R9 →* R9)

@[simp] theorem val_shU (u : R9ˣ) : ((shU u : R9ˣ) : R9) = sh (u : R9) := rfl

theorem shU_neg_one : shU (-1) = -1 := by
  apply Units.ext
  rw [val_shU, Units.val_neg, Units.val_one, map_neg, map_one]

/-- The eight nonuples of `shTab` are the conjugates of `η₂, …, η₉`. -/
theorem shTab_shifts :
    shTab.map Entry.x = [sh η2, sh η3, sh η4, sh η5, sh η6, sh η7, sh η8, sh η9] := by
  decide

/-- The conjugates of the eight units are standard (the table `shTab`). -/
theorem isStd_shU_gen : IsStd (shU H2) ∧ IsStd (shU H3) ∧ IsStd (shU H4) ∧ IsStd (shU H5) ∧
    IsStd (shU H6) ∧ IsStd (shU H7) ∧ IsStd (shU H8) ∧ IsStd (shU H9) := by
  have key : ∀ e ∈ shTab, ∀ g : R9ˣ, sh (g : R9) = e.x → IsStd (shU g) := by
    intro e he g hg
    obtain ⟨w, hw, hx⟩ := exists_isStd_of_entryOK (entryOK_of_mem shTab_ok e he)
    have : shU g = w := Units.ext (by rw [val_shU, hg, hx])
    rw [this]
    exact hw
  have hs := shTab_shifts
  simp only [shTab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at key
  simp only [shTab, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hs
  obtain ⟨k2, k3, k4, k5, k6, k7, k8, k9⟩ := key
  obtain ⟨e2, e3, e4, e5, e6, e7, e8, e9⟩ := hs
  exact ⟨k2 H2 e2.symm, k3 H3 e3.symm, k4 H4 e4.symm, k5 H5 e5.symm, k6 H6 e6.symm,
    k7 H7 e7.symm, k8 H8 e8.symm, k9 H9 e9.symm⟩

/-- **The conjugate of a standard unit is standard.** -/
theorem isStd_shU {u : R9ˣ} (hu : IsStd u) : IsStd (shU u) := by
  obtain ⟨ε, a2, a3, a4, a5, a6, a7, a8, a9, hε, rfl⟩ := hu
  obtain ⟨g2, g3, g4, g5, g6, g7, g8, g9⟩ := isStd_shU_gen
  have hε' : IsStd (shU ε) := by
    rcases hε with rfl | rfl
    · rw [map_one]; exact isStd_one
    · rw [shU_neg_one]; exact isStd_neg_one
  simp only [map_mul, map_zpow]
  exact isStd_mul (isStd_mul (isStd_mul (isStd_mul (isStd_mul (isStd_mul (isStd_mul (isStd_mul hε'
    (isStd_zpow g2 a2)) (isStd_zpow g3 a3)) (isStd_zpow g4 a4)) (isStd_zpow g5 a5))
    (isStd_zpow g6 a6)) (isStd_zpow g7 a7)) (isStd_zpow g8 a8)) (isStd_zpow g9 a9)

/-- A number that is the value of a standard unit. -/
def Good (x : R9) : Prop := ∃ w : R9ˣ, IsStd w ∧ (w : R9) = x

/-- The 72 reducing units are eight units and their conjugates. -/
theorem redTab_shifts : redTab.map Entry.x =
    (([⟨0, 0, -1, -2, 0, -1, -2, -1, -2⟩, ⟨-1, -1, -3, -6, -2, -5, -6, -4, -7⟩,
      ⟨-1, -1, -3, -7, -2, -5, -6, -4, -7⟩, ⟨0, -1, -3, -8, -2, -6, -7, -4, -8⟩,
      ⟨0, 0, -2, -5, -1, -4, -5, -3, -6⟩, ⟨0, 0, -1, -4, -1, -3, -3, -2, -4⟩,
      ⟨0, -1, -3, -7, -2, -5, -6, -4, -7⟩, ⟨0, 0, 2, 6, 1, 4, 5, 3, 6⟩] : List R9).flatMap fun s =>
        [s, sh s, sh (sh s), sh (sh (sh s)), sh (sh (sh (sh s))), sh (sh (sh (sh (sh s)))),
          sh (sh (sh (sh (sh (sh s))))), sh (sh (sh (sh (sh (sh (sh s)))))),
          sh (sh (sh (sh (sh (sh (sh (sh s)))))))]) := by
  decide +kernel

/-! ### Reduced units are small -/

/-- **Reduced units are small**: if none of the 72 reducing units lowers `T u`, then
`T u · T u⁻¹ ≤ 83507`. -/
theorem T_mul_T_le {u w : R9} (huw : u * w = 1) (h : ∀ t ∈ redTab, T u ≤ T (u * t.x)) :
    T u * T w ≤ 83507 := by
  have key := reduction_identity u w
  have e1 : T (u * w) = 9 := by rw [huw, T_one]
  simp only [redTab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at h
  simp only [T_mul_eq] at key e1 h
  obtain ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h20, h21, h22, h23, h24, h25, h26, h27, h28, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    h40, h41, h42, h43, h44, h45, h46, h47, h48, h50, h51, h52, h53, h54, h55, h56, h57, h58, h60,
    h61, h62, h63, h64, h65, h66, h67, h68, h70, h71, h72, h73, h74, h75, h76, h77, h78⟩ := h
  have a00 : 0 ≤ (TM u ⟨0, 0, -1, -2, 0, -1, -2, -1, -2⟩ - T u) *
      TM ⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ w :=
    mul_nonneg (sub_nonneg.2 h00) (T_nonneg _)
  have a01 : 0 ≤ (TM u ⟨-2, 0, 0, -1, -2, 0, -1, -2, -1⟩ - T u) *
      TM ⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ w :=
    mul_nonneg (sub_nonneg.2 h01) (T_nonneg _)
  have a02 : 0 ≤ (TM u ⟨-1, -2, 0, 0, -1, -2, 0, -1, -2⟩ - T u) *
      TM ⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ w :=
    mul_nonneg (sub_nonneg.2 h02) (T_nonneg _)
  have a03 : 0 ≤ (TM u ⟨-2, -1, -2, 0, 0, -1, -2, 0, -1⟩ - T u) *
      TM ⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ w :=
    mul_nonneg (sub_nonneg.2 h03) (T_nonneg _)
  have a04 : 0 ≤ (TM u ⟨-1, -2, -1, -2, 0, 0, -1, -2, 0⟩ - T u) *
      TM ⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ w :=
    mul_nonneg (sub_nonneg.2 h04) (T_nonneg _)
  have a05 : 0 ≤ (TM u ⟨0, -1, -2, -1, -2, 0, 0, -1, -2⟩ - T u) *
      TM ⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ w :=
    mul_nonneg (sub_nonneg.2 h05) (T_nonneg _)
  have a06 : 0 ≤ (TM u ⟨-2, 0, -1, -2, -1, -2, 0, 0, -1⟩ - T u) *
      TM ⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ w :=
    mul_nonneg (sub_nonneg.2 h06) (T_nonneg _)
  have a07 : 0 ≤ (TM u ⟨-1, -2, 0, -1, -2, -1, -2, 0, 0⟩ - T u) *
      TM ⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ w :=
    mul_nonneg (sub_nonneg.2 h07) (T_nonneg _)
  have a08 : 0 ≤ (TM u ⟨0, -1, -2, 0, -1, -2, -1, -2, 0⟩ - T u) *
      TM ⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ w :=
    mul_nonneg (sub_nonneg.2 h08) (T_nonneg _)
  have a10 : 0 ≤ (TM u ⟨-1, -1, -3, -6, -2, -5, -6, -4, -7⟩ - T u) *
      TM ⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ w :=
    mul_nonneg (sub_nonneg.2 h10) (T_nonneg _)
  have a11 : 0 ≤ (TM u ⟨-7, -1, -1, -3, -6, -2, -5, -6, -4⟩ - T u) *
      TM ⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ w :=
    mul_nonneg (sub_nonneg.2 h11) (T_nonneg _)
  have a12 : 0 ≤ (TM u ⟨-4, -7, -1, -1, -3, -6, -2, -5, -6⟩ - T u) *
      TM ⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ w :=
    mul_nonneg (sub_nonneg.2 h12) (T_nonneg _)
  have a13 : 0 ≤ (TM u ⟨-6, -4, -7, -1, -1, -3, -6, -2, -5⟩ - T u) *
      TM ⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ w :=
    mul_nonneg (sub_nonneg.2 h13) (T_nonneg _)
  have a14 : 0 ≤ (TM u ⟨-5, -6, -4, -7, -1, -1, -3, -6, -2⟩ - T u) *
      TM ⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ w :=
    mul_nonneg (sub_nonneg.2 h14) (T_nonneg _)
  have a15 : 0 ≤ (TM u ⟨-2, -5, -6, -4, -7, -1, -1, -3, -6⟩ - T u) *
      TM ⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ w :=
    mul_nonneg (sub_nonneg.2 h15) (T_nonneg _)
  have a16 : 0 ≤ (TM u ⟨-6, -2, -5, -6, -4, -7, -1, -1, -3⟩ - T u) *
      TM ⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ w :=
    mul_nonneg (sub_nonneg.2 h16) (T_nonneg _)
  have a17 : 0 ≤ (TM u ⟨-3, -6, -2, -5, -6, -4, -7, -1, -1⟩ - T u) *
      TM ⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ w :=
    mul_nonneg (sub_nonneg.2 h17) (T_nonneg _)
  have a18 : 0 ≤ (TM u ⟨-1, -3, -6, -2, -5, -6, -4, -7, -1⟩ - T u) *
      TM ⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ w :=
    mul_nonneg (sub_nonneg.2 h18) (T_nonneg _)
  have a20 : 0 ≤ (TM u ⟨-1, -1, -3, -7, -2, -5, -6, -4, -7⟩ - T u) *
      TM ⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ w :=
    mul_nonneg (sub_nonneg.2 h20) (T_nonneg _)
  have a21 : 0 ≤ (TM u ⟨-7, -1, -1, -3, -7, -2, -5, -6, -4⟩ - T u) *
      TM ⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ w :=
    mul_nonneg (sub_nonneg.2 h21) (T_nonneg _)
  have a22 : 0 ≤ (TM u ⟨-4, -7, -1, -1, -3, -7, -2, -5, -6⟩ - T u) *
      TM ⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ w :=
    mul_nonneg (sub_nonneg.2 h22) (T_nonneg _)
  have a23 : 0 ≤ (TM u ⟨-6, -4, -7, -1, -1, -3, -7, -2, -5⟩ - T u) *
      TM ⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ w :=
    mul_nonneg (sub_nonneg.2 h23) (T_nonneg _)
  have a24 : 0 ≤ (TM u ⟨-5, -6, -4, -7, -1, -1, -3, -7, -2⟩ - T u) *
      TM ⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ w :=
    mul_nonneg (sub_nonneg.2 h24) (T_nonneg _)
  have a25 : 0 ≤ (TM u ⟨-2, -5, -6, -4, -7, -1, -1, -3, -7⟩ - T u) *
      TM ⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ w :=
    mul_nonneg (sub_nonneg.2 h25) (T_nonneg _)
  have a26 : 0 ≤ (TM u ⟨-7, -2, -5, -6, -4, -7, -1, -1, -3⟩ - T u) *
      TM ⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ w :=
    mul_nonneg (sub_nonneg.2 h26) (T_nonneg _)
  have a27 : 0 ≤ (TM u ⟨-3, -7, -2, -5, -6, -4, -7, -1, -1⟩ - T u) *
      TM ⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ w :=
    mul_nonneg (sub_nonneg.2 h27) (T_nonneg _)
  have a28 : 0 ≤ (TM u ⟨-1, -3, -7, -2, -5, -6, -4, -7, -1⟩ - T u) *
      TM ⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ w :=
    mul_nonneg (sub_nonneg.2 h28) (T_nonneg _)
  have a30 : 0 ≤ (TM u ⟨0, -1, -3, -8, -2, -6, -7, -4, -8⟩ - T u) *
      TM ⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ w :=
    mul_nonneg (sub_nonneg.2 h30) (T_nonneg _)
  have a31 : 0 ≤ (TM u ⟨-8, 0, -1, -3, -8, -2, -6, -7, -4⟩ - T u) *
      TM ⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ w :=
    mul_nonneg (sub_nonneg.2 h31) (T_nonneg _)
  have a32 : 0 ≤ (TM u ⟨-4, -8, 0, -1, -3, -8, -2, -6, -7⟩ - T u) *
      TM ⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ w :=
    mul_nonneg (sub_nonneg.2 h32) (T_nonneg _)
  have a33 : 0 ≤ (TM u ⟨-7, -4, -8, 0, -1, -3, -8, -2, -6⟩ - T u) *
      TM ⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ w :=
    mul_nonneg (sub_nonneg.2 h33) (T_nonneg _)
  have a34 : 0 ≤ (TM u ⟨-6, -7, -4, -8, 0, -1, -3, -8, -2⟩ - T u) *
      TM ⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ w :=
    mul_nonneg (sub_nonneg.2 h34) (T_nonneg _)
  have a35 : 0 ≤ (TM u ⟨-2, -6, -7, -4, -8, 0, -1, -3, -8⟩ - T u) *
      TM ⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ w :=
    mul_nonneg (sub_nonneg.2 h35) (T_nonneg _)
  have a36 : 0 ≤ (TM u ⟨-8, -2, -6, -7, -4, -8, 0, -1, -3⟩ - T u) *
      TM ⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ w :=
    mul_nonneg (sub_nonneg.2 h36) (T_nonneg _)
  have a37 : 0 ≤ (TM u ⟨-3, -8, -2, -6, -7, -4, -8, 0, -1⟩ - T u) *
      TM ⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ w :=
    mul_nonneg (sub_nonneg.2 h37) (T_nonneg _)
  have a38 : 0 ≤ (TM u ⟨-1, -3, -8, -2, -6, -7, -4, -8, 0⟩ - T u) *
      TM ⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ w :=
    mul_nonneg (sub_nonneg.2 h38) (T_nonneg _)
  have a40 : 0 ≤ (TM u ⟨0, 0, -2, -5, -1, -4, -5, -3, -6⟩ - T u) *
      TM ⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ w :=
    mul_nonneg (sub_nonneg.2 h40) (T_nonneg _)
  have a41 : 0 ≤ (TM u ⟨-6, 0, 0, -2, -5, -1, -4, -5, -3⟩ - T u) *
      TM ⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ w :=
    mul_nonneg (sub_nonneg.2 h41) (T_nonneg _)
  have a42 : 0 ≤ (TM u ⟨-3, -6, 0, 0, -2, -5, -1, -4, -5⟩ - T u) *
      TM ⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ w :=
    mul_nonneg (sub_nonneg.2 h42) (T_nonneg _)
  have a43 : 0 ≤ (TM u ⟨-5, -3, -6, 0, 0, -2, -5, -1, -4⟩ - T u) *
      TM ⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ w :=
    mul_nonneg (sub_nonneg.2 h43) (T_nonneg _)
  have a44 : 0 ≤ (TM u ⟨-4, -5, -3, -6, 0, 0, -2, -5, -1⟩ - T u) *
      TM ⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ w :=
    mul_nonneg (sub_nonneg.2 h44) (T_nonneg _)
  have a45 : 0 ≤ (TM u ⟨-1, -4, -5, -3, -6, 0, 0, -2, -5⟩ - T u) *
      TM ⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ w :=
    mul_nonneg (sub_nonneg.2 h45) (T_nonneg _)
  have a46 : 0 ≤ (TM u ⟨-5, -1, -4, -5, -3, -6, 0, 0, -2⟩ - T u) *
      TM ⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ w :=
    mul_nonneg (sub_nonneg.2 h46) (T_nonneg _)
  have a47 : 0 ≤ (TM u ⟨-2, -5, -1, -4, -5, -3, -6, 0, 0⟩ - T u) *
      TM ⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ w :=
    mul_nonneg (sub_nonneg.2 h47) (T_nonneg _)
  have a48 : 0 ≤ (TM u ⟨0, -2, -5, -1, -4, -5, -3, -6, 0⟩ - T u) *
      TM ⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ w :=
    mul_nonneg (sub_nonneg.2 h48) (T_nonneg _)
  have a50 : 0 ≤ (TM u ⟨0, 0, -1, -4, -1, -3, -3, -2, -4⟩ - T u) *
      TM ⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ w :=
    mul_nonneg (sub_nonneg.2 h50) (T_nonneg _)
  have a51 : 0 ≤ (TM u ⟨-4, 0, 0, -1, -4, -1, -3, -3, -2⟩ - T u) *
      TM ⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ w :=
    mul_nonneg (sub_nonneg.2 h51) (T_nonneg _)
  have a52 : 0 ≤ (TM u ⟨-2, -4, 0, 0, -1, -4, -1, -3, -3⟩ - T u) *
      TM ⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ w :=
    mul_nonneg (sub_nonneg.2 h52) (T_nonneg _)
  have a53 : 0 ≤ (TM u ⟨-3, -2, -4, 0, 0, -1, -4, -1, -3⟩ - T u) *
      TM ⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ w :=
    mul_nonneg (sub_nonneg.2 h53) (T_nonneg _)
  have a54 : 0 ≤ (TM u ⟨-3, -3, -2, -4, 0, 0, -1, -4, -1⟩ - T u) *
      TM ⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ w :=
    mul_nonneg (sub_nonneg.2 h54) (T_nonneg _)
  have a55 : 0 ≤ (TM u ⟨-1, -3, -3, -2, -4, 0, 0, -1, -4⟩ - T u) *
      TM ⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ w :=
    mul_nonneg (sub_nonneg.2 h55) (T_nonneg _)
  have a56 : 0 ≤ (TM u ⟨-4, -1, -3, -3, -2, -4, 0, 0, -1⟩ - T u) *
      TM ⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ w :=
    mul_nonneg (sub_nonneg.2 h56) (T_nonneg _)
  have a57 : 0 ≤ (TM u ⟨-1, -4, -1, -3, -3, -2, -4, 0, 0⟩ - T u) *
      TM ⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ w :=
    mul_nonneg (sub_nonneg.2 h57) (T_nonneg _)
  have a58 : 0 ≤ (TM u ⟨0, -1, -4, -1, -3, -3, -2, -4, 0⟩ - T u) *
      TM ⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ w :=
    mul_nonneg (sub_nonneg.2 h58) (T_nonneg _)
  have a60 : 0 ≤ (TM u ⟨0, -1, -3, -7, -2, -5, -6, -4, -7⟩ - T u) *
      TM ⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ w :=
    mul_nonneg (sub_nonneg.2 h60) (T_nonneg _)
  have a61 : 0 ≤ (TM u ⟨-7, 0, -1, -3, -7, -2, -5, -6, -4⟩ - T u) *
      TM ⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ w :=
    mul_nonneg (sub_nonneg.2 h61) (T_nonneg _)
  have a62 : 0 ≤ (TM u ⟨-4, -7, 0, -1, -3, -7, -2, -5, -6⟩ - T u) *
      TM ⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ w :=
    mul_nonneg (sub_nonneg.2 h62) (T_nonneg _)
  have a63 : 0 ≤ (TM u ⟨-6, -4, -7, 0, -1, -3, -7, -2, -5⟩ - T u) *
      TM ⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ w :=
    mul_nonneg (sub_nonneg.2 h63) (T_nonneg _)
  have a64 : 0 ≤ (TM u ⟨-5, -6, -4, -7, 0, -1, -3, -7, -2⟩ - T u) *
      TM ⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ w :=
    mul_nonneg (sub_nonneg.2 h64) (T_nonneg _)
  have a65 : 0 ≤ (TM u ⟨-2, -5, -6, -4, -7, 0, -1, -3, -7⟩ - T u) *
      TM ⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ w :=
    mul_nonneg (sub_nonneg.2 h65) (T_nonneg _)
  have a66 : 0 ≤ (TM u ⟨-7, -2, -5, -6, -4, -7, 0, -1, -3⟩ - T u) *
      TM ⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ w :=
    mul_nonneg (sub_nonneg.2 h66) (T_nonneg _)
  have a67 : 0 ≤ (TM u ⟨-3, -7, -2, -5, -6, -4, -7, 0, -1⟩ - T u) *
      TM ⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ w :=
    mul_nonneg (sub_nonneg.2 h67) (T_nonneg _)
  have a68 : 0 ≤ (TM u ⟨-1, -3, -7, -2, -5, -6, -4, -7, 0⟩ - T u) *
      TM ⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ w :=
    mul_nonneg (sub_nonneg.2 h68) (T_nonneg _)
  have a70 : 0 ≤ (TM u ⟨0, 0, 2, 6, 1, 4, 5, 3, 6⟩ - T u) *
      TM ⟨-53, -206, -736, -1833, -442, -1367, -1636, -1056, -1937⟩ w :=
    mul_nonneg (sub_nonneg.2 h70) (T_nonneg _)
  have a71 : 0 ≤ (TM u ⟨6, 0, 0, 2, 6, 1, 4, 5, 3⟩ - T u) *
      TM ⟨-1937, -53, -206, -736, -1833, -442, -1367, -1636, -1056⟩ w :=
    mul_nonneg (sub_nonneg.2 h71) (T_nonneg _)
  have a72 : 0 ≤ (TM u ⟨3, 6, 0, 0, 2, 6, 1, 4, 5⟩ - T u) *
      TM ⟨-1056, -1937, -53, -206, -736, -1833, -442, -1367, -1636⟩ w :=
    mul_nonneg (sub_nonneg.2 h72) (T_nonneg _)
  have a73 : 0 ≤ (TM u ⟨5, 3, 6, 0, 0, 2, 6, 1, 4⟩ - T u) *
      TM ⟨-1636, -1056, -1937, -53, -206, -736, -1833, -442, -1367⟩ w :=
    mul_nonneg (sub_nonneg.2 h73) (T_nonneg _)
  have a74 : 0 ≤ (TM u ⟨4, 5, 3, 6, 0, 0, 2, 6, 1⟩ - T u) *
      TM ⟨-1367, -1636, -1056, -1937, -53, -206, -736, -1833, -442⟩ w :=
    mul_nonneg (sub_nonneg.2 h74) (T_nonneg _)
  have a75 : 0 ≤ (TM u ⟨1, 4, 5, 3, 6, 0, 0, 2, 6⟩ - T u) *
      TM ⟨-442, -1367, -1636, -1056, -1937, -53, -206, -736, -1833⟩ w :=
    mul_nonneg (sub_nonneg.2 h75) (T_nonneg _)
  have a76 : 0 ≤ (TM u ⟨6, 1, 4, 5, 3, 6, 0, 0, 2⟩ - T u) *
      TM ⟨-1833, -442, -1367, -1636, -1056, -1937, -53, -206, -736⟩ w :=
    mul_nonneg (sub_nonneg.2 h76) (T_nonneg _)
  have a77 : 0 ≤ (TM u ⟨2, 6, 1, 4, 5, 3, 6, 0, 0⟩ - T u) *
      TM ⟨-736, -1833, -442, -1367, -1636, -1056, -1937, -53, -206⟩ w :=
    mul_nonneg (sub_nonneg.2 h77) (T_nonneg _)
  have a78 : 0 ≤ (TM u ⟨0, 2, 6, 1, 4, 5, 3, 6, 0⟩ - T u) *
      TM ⟨-206, -736, -1833, -442, -1367, -1636, -1056, -1937, -53⟩ w :=
    mul_nonneg (sub_nonneg.2 h78) (T_nonneg _)
  have b1 : 0 ≤ TM u (sh w) := T_nonneg _
  have b2 : 0 ≤ TM u (sh (sh w)) := T_nonneg _
  have b3 : 0 ≤ TM u (sh (sh (sh w))) := T_nonneg _
  have b4 : 0 ≤ TM u (sh (sh (sh (sh w)))) := T_nonneg _
  have b5 : 0 ≤ TM u (sh (sh (sh (sh (sh w))))) := T_nonneg _
  have b6 : 0 ≤ TM u (sh (sh (sh (sh (sh (sh w)))))) := T_nonneg _
  have b8 : 0 ≤ TM u (sh (sh (sh (sh (sh (sh (sh (sh w)))))))) := T_nonneg _
  linarith

/-- So one of `T u`, `T u⁻¹` is at most 288. -/
theorem small_or_small {u w : R9} (huw : u * w = 1) (h : ∀ t ∈ redTab, T u ≤ T (u * t.x)) :
    T u ≤ 288 ∨ T w ≤ 288 := by
  have h1 := T_mul_T_le huw h
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  nlinarith [hcon.1, hcon.2]

/-! ### The search for the small numbers is sound

`UnitCheck.lean` defines a search (`chk3`, `lev3`, …, `lev8`, `leafOK`) over the numbers written
with the offsets `y_i = x_i + x0`, and `UnitTab*.lean` run it in the kernel (`blocks_ok`). Here:
what a successful run means. -/

theorem mem_rngN {x0 y : ℕ} : y ∈ rngN x0 ↔ y ≤ 2 * x0 := by
  rw [rngN, List.mem_range]
  omega

/-- **What a successful walk says**: every value is closed by `f`, or passes `g` with some
certificate. -/
theorem walk_sound {C : Type} (f : ℕ → Bool) (g : ℕ → C → Bool) :
    ∀ (l : List ℕ) (cs : List C), walk f g l cs = true →
      ∀ y ∈ l, f y = true ∨ ∃ c, g y c = true
  | [], _, _, y, hy => absurd hy List.not_mem_nil
  | a :: l, cs, h, y, hy => by
    unfold walk at h
    by_cases hf : f a = true
    · simp only [hf, ↓reduceIte] at h
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inl hf
      · exact walk_sound f g l cs h y hy'
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      cases cs with
      | nil => exact absurd h Bool.false_ne_true
      | cons c cs' =>
        rw [Bool.and_eq_true] at h
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inr ⟨c, h.1⟩
        · exact walk_sound f g l cs' h.2 y hy'

/-- **The bound behind the pruning.** Split the nine components into `k` fixed ones (sum `s`,
sum of squares `q`) and `m = 9 − k` others (sum `Y`, sum of squares `Q`, so `Y² ≤ m·Q`); write
`k1 = 2k + 1 = 19 − 2m`. Then `k1·T ≥ 19·(k1·q − 2s²)`, because

    m·[k1·T − 19·(k1·q − 2s²)] = 19·k1·(m·Q − Y²) + (k1·Y − 2m·s)². -/
theorem T_lower {k1 m s q Y Q : ℤ} (hm : 0 < m) (hk1 : k1 = 19 - 2 * m) (hk : 0 ≤ k1)
    (hCS : Y * Y ≤ m * Q) :
    19 * (k1 * q - 2 * (s * s)) ≤ k1 * (19 * (q + Q) - 2 * ((s + Y) * (s + Y))) := by
  have e : m * (k1 * (19 * (q + Q) - 2 * ((s + Y) * (s + Y))) - 19 * (k1 * q - 2 * (s * s))) =
      19 * k1 * (m * Q - Y * Y) + (k1 * Y - 2 * m * s) ^ 2 := by
    subst hk1
    ring
  have h1 : 0 ≤ m * (k1 * (19 * (q + Q) - 2 * ((s + Y) * (s + Y))) -
      19 * (k1 * q - 2 * (s * s))) := by
    rw [e]
    exact add_nonneg (mul_nonneg (mul_nonneg (by omega) hk) (sub_nonneg.2 hCS)) (sq_nonneg _)
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h1 hm)

/-- **The pruning in the offset form.** The `k` fixed components are `x_i = y_i − x0` (the first
one is `x0` itself, `y_0 = 2·x0`), with `S = Σ y_i` and `Q = Σ y_i²`; then

    (2k+1)·Σ x_i² − 2·(Σ x_i)² = (2k+1)·Q + k·x0² − 2·S·(S + x0),

and a branch that is pruned has no number with `T ≤ 288`. -/
theorem lt_of_prune {k k1 m x0 S Q Y Q' : ℤ} (hm : 0 < m) (hk1 : k1 = 19 - 2 * m)
    (hk : k1 = 2 * k + 1) (hpos : 0 < k1) (hCS : Y * Y ≤ m * Q')
    (hp : 288 * k1 + 38 * (S * (S + x0)) < 19 * (k1 * Q + k * (x0 * x0))) :
    288 < 19 * (Q - 2 * x0 * S + k * (x0 * x0) + Q') -
      2 * ((S - k * x0 + Y) * (S - k * x0 + Y)) := by
  have h := T_lower (s := S - k * x0) (q := Q - 2 * x0 * S + k * (x0 * x0)) hm hk1 hpos.le hCS
  have e : 19 * (k1 * (Q - 2 * x0 * S + k * (x0 * x0)) - 2 * ((S - k * x0) * (S - k * x0))) =
      19 * (k1 * Q + k * (x0 * x0)) - 38 * (S * (S + x0)) := by
    subst hk
    ring
  have h2 : k1 * 288 < k1 * (19 * (Q - 2 * x0 * S + k * (x0 * x0) + Q') -
      2 * ((S - k * x0 + Y) * (S - k * x0 + Y))) := by
    linarith
  exact lt_of_mul_lt_mul_left h2 hpos.le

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

theorem cs6 (a b c d e f : ℤ) :
    (a + b + c + d + e + f) * (a + b + c + d + e + f) ≤
      6 * (a * a + b * b + c * c + d * d + e * e + f * f) := by
  linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (a - f), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (b - f),
    sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (c - f), sq_nonneg (d - e), sq_nonneg (d - f),
    sq_nonneg (e - f)]

theorem cs8 (a b c d e f g h : ℤ) :
    (a + b + c + d + e + f + g + h) * (a + b + c + d + e + f + g + h) ≤
      8 * (a * a + b * b + c * c + d * d + e * e + f * f + g * g + h * h) := by
  linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (a - f), sq_nonneg (a - g), sq_nonneg (a - h), sq_nonneg (b - c), sq_nonneg (b - d),
    sq_nonneg (b - e), sq_nonneg (b - f), sq_nonneg (b - g), sq_nonneg (b - h), sq_nonneg (c - d),
    sq_nonneg (c - e), sq_nonneg (c - f), sq_nonneg (c - g), sq_nonneg (c - h), sq_nonneg (d - e),
    sq_nonneg (d - f), sq_nonneg (d - g), sq_nonneg (d - h), sq_nonneg (e - f), sq_nonneg (e - g),
    sq_nonneg (e - h), sq_nonneg (f - g), sq_nonneg (f - h), sq_nonneg (g - h)]

/-- A branch closed with three components fixed has no number with `T ≤ 288`. -/
theorem lt_of_prune3 {x0 y1 y2 : ℕ} (y3 y4 y5 y6 y7 y8 : ℕ)
    (h : prune 3 7 x0 (2 * x0 + y1 + y2) (4 * (x0 * x0) + y1 * y1 + y2 * y2) = true) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) := by
  rw [prune, decide_eq_true_eq] at h
  have h' := Int.ofNat_lt.mpr h
  push_cast at h'
  have e : T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) =
      19 * ((4 * ((x0 : ℤ) * x0) + y1 * y1 + y2 * y2) - 2 * (x0 : ℤ) * (2 * (x0 : ℤ) + y1 + y2) +
        3 * ((x0 : ℤ) * x0) + (((y3 : ℤ) - x0) * ((y3 : ℤ) - x0) +
        ((y4 : ℤ) - x0) * ((y4 : ℤ) - x0) + ((y5 : ℤ) - x0) * ((y5 : ℤ) - x0) +
        ((y6 : ℤ) - x0) * ((y6 : ℤ) - x0) + ((y7 : ℤ) - x0) * ((y7 : ℤ) - x0) +
        ((y8 : ℤ) - x0) * ((y8 : ℤ) - x0))) -
        2 * (((2 * (x0 : ℤ) + y1 + y2) - 3 * (x0 : ℤ) + (((y3 : ℤ) - x0) + ((y4 : ℤ) - x0) +
          ((y5 : ℤ) - x0) + ((y6 : ℤ) - x0) + ((y7 : ℤ) - x0) + ((y8 : ℤ) - x0))) * ((2 * (x0 : ℤ) +
          y1 + y2) - 3 * (x0 : ℤ) + (((y3 : ℤ) - x0) + ((y4 : ℤ) - x0) + ((y5 : ℤ) - x0) +
          ((y6 : ℤ) - x0) + ((y7 : ℤ) - x0) + ((y8 : ℤ) - x0)))) := by
    simp only [T, toR]
    ring
  rw [e]
  exact lt_of_prune (k := 3) (k1 := 7) (m := 6) (by omega) (by omega) (by omega) (by omega)
    (cs6 _ _ _ _ _ _) (by linarith)

/-- A branch closed with four components fixed has no number with `T ≤ 288`. -/
theorem lt_of_prune4 {x0 y1 y2 y3 : ℕ} (y4 y5 y6 y7 y8 : ℕ)
    (h : prune 4 9 x0 (2 * x0 + y1 + y2 + y3)
      (4 * (x0 * x0) + y1 * y1 + y2 * y2 + y3 * y3) = true) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) := by
  rw [prune, decide_eq_true_eq] at h
  have h' := Int.ofNat_lt.mpr h
  push_cast at h'
  have e : T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) =
      19 * ((4 * ((x0 : ℤ) * x0) + y1 * y1 + y2 * y2 + y3 * y3) - 2 * (x0 : ℤ) * (2 * (x0 : ℤ) +
        y1 + y2 + y3) + 4 * ((x0 : ℤ) * x0) + (((y4 : ℤ) - x0) * ((y4 : ℤ) - x0) +
        ((y5 : ℤ) - x0) * ((y5 : ℤ) - x0) + ((y6 : ℤ) - x0) * ((y6 : ℤ) - x0) +
        ((y7 : ℤ) - x0) * ((y7 : ℤ) - x0) + ((y8 : ℤ) - x0) * ((y8 : ℤ) - x0))) -
        2 * (((2 * (x0 : ℤ) + y1 + y2 + y3) - 4 * (x0 : ℤ) + (((y4 : ℤ) - x0) + ((y5 : ℤ) - x0) +
          ((y6 : ℤ) - x0) + ((y7 : ℤ) - x0) + ((y8 : ℤ) - x0))) * ((2 * (x0 : ℤ) + y1 + y2 +
          y3) - 4 * (x0 : ℤ) + (((y4 : ℤ) - x0) + ((y5 : ℤ) - x0) + ((y6 : ℤ) - x0) +
          ((y7 : ℤ) - x0) + ((y8 : ℤ) - x0)))) := by
    simp only [T, toR]
    ring
  rw [e]
  exact lt_of_prune (k := 4) (k1 := 9) (m := 5) (by omega) (by omega) (by omega) (by omega)
    (cs5 _ _ _ _ _) (by linarith)

/-- A branch closed with five components fixed has no number with `T ≤ 288`. -/
theorem lt_of_prune5 {x0 y1 y2 y3 y4 : ℕ} (y5 y6 y7 y8 : ℕ)
    (h : prune 5 11 x0 (2 * x0 + y1 + y2 + y3 + y4)
      (4 * (x0 * x0) + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4) = true) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) := by
  rw [prune, decide_eq_true_eq] at h
  have h' := Int.ofNat_lt.mpr h
  push_cast at h'
  have e : T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) =
      19 * ((4 * ((x0 : ℤ) * x0) + y1 * y1 + y2 * y2 + y3 * y3 +
        y4 * y4) - 2 * (x0 : ℤ) * (2 * (x0 : ℤ) + y1 + y2 + y3 + y4) + 5 * ((x0 : ℤ) * x0) +
        (((y5 : ℤ) - x0) * ((y5 : ℤ) - x0) + ((y6 : ℤ) - x0) * ((y6 : ℤ) - x0) +
        ((y7 : ℤ) - x0) * ((y7 : ℤ) - x0) + ((y8 : ℤ) - x0) * ((y8 : ℤ) - x0))) -
        2 * (((2 * (x0 : ℤ) + y1 + y2 + y3 + y4) - 5 * (x0 : ℤ) + (((y5 : ℤ) - x0) +
          ((y6 : ℤ) - x0) + ((y7 : ℤ) - x0) + ((y8 : ℤ) - x0))) * ((2 * (x0 : ℤ) + y1 + y2 + y3 +
          y4) - 5 * (x0 : ℤ) + (((y5 : ℤ) - x0) + ((y6 : ℤ) - x0) + ((y7 : ℤ) - x0) +
          ((y8 : ℤ) - x0)))) := by
    simp only [T, toR]
    ring
  rw [e]
  exact lt_of_prune (k := 5) (k1 := 11) (m := 4) (by omega) (by omega) (by omega) (by omega)
    (cs4 _ _ _ _) (by linarith)

/-- A branch closed with six components fixed has no number with `T ≤ 288`. -/
theorem lt_of_prune6 {x0 y1 y2 y3 y4 y5 : ℕ} (y6 y7 y8 : ℕ)
    (h : prune 6 13 x0 (2 * x0 + y1 + y2 + y3 + y4 + y5)
      (4 * (x0 * x0) + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5) = true) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) := by
  rw [prune, decide_eq_true_eq] at h
  have h' := Int.ofNat_lt.mpr h
  push_cast at h'
  have e : T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) =
      19 * ((4 * ((x0 : ℤ) * x0) + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 +
        y5 * y5) - 2 * (x0 : ℤ) * (2 * (x0 : ℤ) + y1 + y2 + y3 + y4 + y5) + 6 * ((x0 : ℤ) * x0) +
        (((y6 : ℤ) - x0) * ((y6 : ℤ) - x0) + ((y7 : ℤ) - x0) * ((y7 : ℤ) - x0) +
        ((y8 : ℤ) - x0) * ((y8 : ℤ) - x0))) -
        2 * (((2 * (x0 : ℤ) + y1 + y2 + y3 + y4 + y5) - 6 * (x0 : ℤ) + (((y6 : ℤ) - x0) +
          ((y7 : ℤ) - x0) + ((y8 : ℤ) - x0))) * ((2 * (x0 : ℤ) + y1 + y2 + y3 + y4 +
          y5) - 6 * (x0 : ℤ) + (((y6 : ℤ) - x0) + ((y7 : ℤ) - x0) + ((y8 : ℤ) - x0)))) := by
    simp only [T, toR]
    ring
  rw [e]
  exact lt_of_prune (k := 6) (k1 := 13) (m := 3) (by omega) (by omega) (by omega) (by omega)
    (cs3 _ _ _) (by linarith)

/-- A branch closed with seven components fixed has no number with `T ≤ 288`. -/
theorem lt_of_prune7 {x0 y1 y2 y3 y4 y5 y6 : ℕ} (y7 y8 : ℕ)
    (h : prune 7 15 x0 (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6)
      (4 * (x0 * x0) + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5 + y6 * y6) = true) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) := by
  rw [prune, decide_eq_true_eq] at h
  have h' := Int.ofNat_lt.mpr h
  push_cast at h'
  have e : T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) =
      19 * ((4 * ((x0 : ℤ) * x0) + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5 +
        y6 * y6) - 2 * (x0 : ℤ) * (2 * (x0 : ℤ) + y1 + y2 + y3 + y4 + y5 + y6) +
        7 * ((x0 : ℤ) * x0) + (((y7 : ℤ) - x0) * ((y7 : ℤ) - x0) +
        ((y8 : ℤ) - x0) * ((y8 : ℤ) - x0))) -
        2 * (((2 * (x0 : ℤ) + y1 + y2 + y3 + y4 + y5 + y6) - 7 * (x0 : ℤ) + (((y7 : ℤ) - x0) +
          ((y8 : ℤ) - x0))) * ((2 * (x0 : ℤ) + y1 + y2 + y3 + y4 + y5 + y6) - 7 * (x0 : ℤ) +
          (((y7 : ℤ) - x0) + ((y8 : ℤ) - x0)))) := by
    simp only [T, toR]
    ring
  rw [e]
  exact lt_of_prune (k := 7) (k1 := 15) (m := 2) (by omega) (by omega) (by omega) (by omega)
    (cs2 _ _) (by linarith)

/-- A branch closed with eight components fixed has no number with `T ≤ 288`. -/
theorem lt_of_prune8 {x0 y1 y2 y3 y4 y5 y6 y7 : ℕ} (y8 : ℕ)
    (h : prune 8 17 x0
      (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7)
      (4 * (x0 * x0) + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5 + y6 * y6 +
        y7 * y7) = true) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) := by
  rw [prune, decide_eq_true_eq] at h
  have h' := Int.ofNat_lt.mpr h
  push_cast at h'
  have e : T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) =
      19 * ((4 * ((x0 : ℤ) * x0) + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5 + y6 * y6 +
        y7 * y7) - 2 * (x0 : ℤ) * (2 * (x0 : ℤ) + y1 + y2 + y3 + y4 + y5 + y6 + y7) +
        8 * ((x0 : ℤ) * x0) + (((y8 : ℤ) - x0) * ((y8 : ℤ) - x0))) -
        2 * (((2 * (x0 : ℤ) + y1 + y2 + y3 + y4 + y5 + y6 + y7) - 8 * (x0 : ℤ) +
          (((y8 : ℤ) - x0))) * ((2 * (x0 : ℤ) + y1 + y2 + y3 + y4 + y5 + y6 + y7) - 8 * (x0 : ℤ) +
          (((y8 : ℤ) - x0)))) := by
    simp only [T, toR]
    ring
  rw [e]
  exact lt_of_prune (k := 8) (k1 := 17) (m := 1) (by omega) (by omega) (by omega) (by omega)
    (one_mul _).ge (by linarith)

/-- All nine components fixed: `big` says that the trace form is above 288
(`19·Q + 9·x0² − 2·S·(S + x0) = T`). -/
theorem big_iff {x0 y1 y2 y3 y4 y5 y6 y7 y8 : ℕ} :
    big x0 (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8)
        (4 * (x0 * x0) + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5 + y6 * y6 + y7 * y7 +
          y8 * y8) = true ↔
      288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) := by
  have e : T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) =
      19 * (4 * ((x0 : ℤ) * x0) + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5 + y6 * y6 +
        y7 * y7 + y8 * y8) + 9 * ((x0 : ℤ) * x0) -
        2 * ((2 * (x0 : ℤ) + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8) * (2 * (x0 : ℤ) + y1 + y2 + y3 +
          y4 + y5 + y6 + y7 + y8 + x0)) := by
    simp only [T, toR]
    ring
  rw [big, decide_eq_true_eq, ← Int.ofNat_lt, e]
  push_cast
  constructor <;> intro h <;> linarith

/-- The search below eight fixed components is sound. -/
theorem lev8_sound {rs : List R9} {x0 y1 y2 y3 y4 y5 y6 y7 : ℕ} {cs : List ℕ}
    (h : lev8 rs (rngN x0) x0 y1 y2 y3 y4 y5 y6 y7
      (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7)
      (4 * (x0 * x0) + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5 + y6 * y6 +
        y7 * y7) cs = true)
    (y8 : ℕ) (u8 : y8 ≤ 2 * x0) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) ∨
      ∃ c, leafOK rs x0 y1 y2 y3 y4 y5 y6 y7 y8
        (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8) c = true := by
  unfold lev8 at h
  rcases walk_sound _ _ _ _ h y8 (mem_rngN.mpr u8) with hp | ⟨c, hc⟩
  · exact Or.inl (big_iff.mp hp)
  · exact Or.inr ⟨c, hc⟩

/-- The search below seven fixed components is sound. -/
theorem lev7_sound {rs : List R9} {x0 y1 y2 y3 y4 y5 y6 : ℕ} {cs : List (List ℕ)}
    (h : lev7 rs (rngN x0) x0 y1 y2 y3 y4 y5 y6 (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6)
      (4 * (x0 * x0) + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5 + y6 * y6) cs = true)
    (y7 y8 : ℕ) (u7 : y7 ≤ 2 * x0) (u8 : y8 ≤ 2 * x0) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) ∨
      ∃ c, leafOK rs x0 y1 y2 y3 y4 y5 y6 y7 y8
        (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8) c = true := by
  unfold lev7 at h
  rcases walk_sound _ _ _ _ h y7 (mem_rngN.mpr u7) with hp | ⟨c, hc⟩
  · exact Or.inl (lt_of_prune8 y8 hp)
  · exact lev8_sound hc y8 u8

/-- The search below six fixed components is sound. -/
theorem lev6_sound {rs : List R9} {x0 y1 y2 y3 y4 y5 : ℕ} {cs : List (List (List ℕ))}
    (h : lev6 rs (rngN x0) x0 y1 y2 y3 y4 y5 (2 * x0 + y1 + y2 + y3 + y4 + y5)
      (4 * (x0 * x0) + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5) cs = true)
    (y6 y7 y8 : ℕ) (u6 : y6 ≤ 2 * x0) (u7 : y7 ≤ 2 * x0) (u8 : y8 ≤ 2 * x0) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) ∨
      ∃ c, leafOK rs x0 y1 y2 y3 y4 y5 y6 y7 y8
        (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8) c = true := by
  unfold lev6 at h
  rcases walk_sound _ _ _ _ h y6 (mem_rngN.mpr u6) with hp | ⟨c, hc⟩
  · exact Or.inl (lt_of_prune7 y7 y8 hp)
  · exact lev7_sound hc y7 y8 u7 u8

/-- The search below five fixed components is sound. -/
theorem lev5_sound {rs : List R9} {x0 y1 y2 y3 y4 : ℕ} {cs : List (List (List (List ℕ)))}
    (h : lev5 rs (rngN x0) x0 y1 y2 y3 y4 (2 * x0 + y1 + y2 + y3 + y4)
      (4 * (x0 * x0) + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4) cs = true)
    (y5 y6 y7 y8 : ℕ) (u5 : y5 ≤ 2 * x0) (u6 : y6 ≤ 2 * x0) (u7 : y7 ≤ 2 * x0) (u8 : y8 ≤ 2 * x0) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) ∨
      ∃ c, leafOK rs x0 y1 y2 y3 y4 y5 y6 y7 y8
        (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8) c = true := by
  unfold lev5 at h
  rcases walk_sound _ _ _ _ h y5 (mem_rngN.mpr u5) with hp | ⟨c, hc⟩
  · exact Or.inl (lt_of_prune6 y6 y7 y8 hp)
  · exact lev6_sound hc y6 y7 y8 u6 u7 u8

/-- The search below four fixed components is sound. -/
theorem lev4_sound {rs : List R9} {x0 y1 y2 y3 : ℕ} {cs : List (List (List (List (List ℕ))))}
    (h : lev4 rs (rngN x0) x0 y1 y2 y3 (2 * x0 + y1 + y2 + y3)
      (4 * (x0 * x0) + y1 * y1 + y2 * y2 + y3 * y3) cs = true)
    (y4 y5 y6 y7 y8 : ℕ) (u4 : y4 ≤ 2 * x0) (u5 : y5 ≤ 2 * x0) (u6 : y6 ≤ 2 * x0) (u7 : y7 ≤ 2 * x0)
    (u8 : y8 ≤ 2 * x0) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) ∨
      ∃ c, leafOK rs x0 y1 y2 y3 y4 y5 y6 y7 y8
        (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8) c = true := by
  unfold lev4 at h
  rcases walk_sound _ _ _ _ h y4 (mem_rngN.mpr u4) with hp | ⟨c, hc⟩
  · exact Or.inl (lt_of_prune5 y5 y6 y7 y8 hp)
  · exact lev5_sound hc y5 y6 y7 y8 u5 u6 u7 u8

/-- The search below three fixed components is sound. -/
theorem lev3_sound {rs : List R9} {x0 y1 y2 : ℕ} {cs : C3}
    (h : lev3 rs (rngN x0) x0 y1 y2 (2 * x0 + y1 + y2)
      (4 * (x0 * x0) + y1 * y1 + y2 * y2) cs = true)
    (y3 y4 y5 y6 y7 y8 : ℕ) (u3 : y3 ≤ 2 * x0) (u4 : y4 ≤ 2 * x0) (u5 : y5 ≤ 2 * x0)
    (u6 : y6 ≤ 2 * x0) (u7 : y7 ≤ 2 * x0) (u8 : y8 ≤ 2 * x0) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) ∨
      ∃ c, leafOK rs x0 y1 y2 y3 y4 y5 y6 y7 y8
        (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8) c = true := by
  unfold lev3 at h
  rcases walk_sound _ _ _ _ h y3 (mem_rngN.mpr u3) with hp | ⟨c, hc⟩
  · exact Or.inl (lt_of_prune4 y4 y5 y6 y7 y8 hp)
  · exact lev4_sound hc y4 y5 y6 y7 y8 u4 u5 u6 u7 u8

/-- **The search below three fixed components is sound**: if `chk3 rs x0 y1 y2 cs` succeeds,
every number `toR x0 y1 … y8` with `y_i ≤ 2·x0` has `T > 288` or comes with a certificate. -/
theorem chk3_sound {rs : List R9} {x0 y1 y2 : ℕ} {cs : C3} (h : chk3 rs x0 y1 y2 cs = true)
    (y3 y4 y5 y6 y7 y8 : ℕ) (u3 : y3 ≤ 2 * x0) (u4 : y4 ≤ 2 * x0) (u5 : y5 ≤ 2 * x0)
    (u6 : y6 ≤ 2 * x0) (u7 : y7 ≤ 2 * x0) (u8 : y8 ≤ 2 * x0) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) ∨
      ∃ c, leafOK rs x0 y1 y2 y3 y4 y5 y6 y7 y8
        (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8) c = true := by
  rw [chk3, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (lt_of_prune3 y3 y4 y5 y6 y7 y8 h)
  · exact lev3_sound h y3 y4 y5 y6 y7 y8 u3 u4 u5 u6 u7 u8

/-- The third component runs over a list, each value with a certificate of its own. -/
theorem chk3all_sound (rs : List R9) (x0 y1 : ℕ) :
    ∀ (l : List ℕ) (cs : List C3), chk3all rs x0 y1 l cs = true →
      ∀ y ∈ l, ∃ c, chk3 rs x0 y1 y c = true
  | [], _, _, y, hy => absurd hy List.not_mem_nil
  | _ :: _, [], h, _, _ => absurd h Bool.false_ne_true
  | a :: l, c :: cs, h, y, hy => by
    rw [chk3all, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨c, h.1⟩
    · exact chk3all_sound rs x0 y1 l cs h.2 y hy'

/-- What a successful run over a list of blocks says about each block. -/
theorem chk2all_mem (rs : List R9) : ∀ {l : List (ℕ × ℕ × List C3)}, chk2all rs l = true →
    ∀ (x0 y1 : ℕ) (cs : List C3), (x0, y1, cs) ∈ l → chk3all rs x0 y1 (rngN x0) cs = true
  | [], _, _, _, _, hm => absurd hm List.not_mem_nil
  | (z0, z1, t) :: l, h, x0, y1, cs, hm => by
    rw [chk2all, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with e | hm'
    · obtain ⟨rfl, rfl, rfl⟩ : x0 = z0 ∧ y1 = z1 ∧ cs = t := by
        simpa only [Prod.mk.injEq] using e
      exact h.1
    · exact chk2all_mem rs h.2 x0 y1 cs hm'

/-- The 48 blocks are all the pairs `(x0, y1)` with `1 ≤ x0 ≤ 6`, `y1 ≤ 2·x0` (a
computation). -/
theorem blocks_cover : ∀ x0 ∈ [1, 2, 3, 4, 5, 6], ∀ y1 ∈ rngN x0,
    (blocks.any fun b => b.1 == x0 && b.2.1 == y1) = true := by
  decide +kernel

theorem exists_block {x0 y1 : ℕ} (h1 : 1 ≤ x0) (h6 : x0 ≤ 6) (hu : y1 ≤ 2 * x0) :
    ∃ cs, (x0, y1, cs) ∈ blocks := by
  have hx0 : x0 ∈ [1, 2, 3, 4, 5, 6] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have h := blocks_cover x0 hx0 y1 (mem_rngN.mpr hu)
  rw [List.any_eq_true] at h
  obtain ⟨⟨z0, z1, cs⟩, hm, hb⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨cs, hm⟩

/-- **The search is sound**: every number `toR x0 y1 … y8` with `1 ≤ x0 ≤ 6` and `y_i ≤ 2·x0`
has `T > 288` or comes with a certificate that `leafOK` accepts. -/
theorem search_sound {x0 y1 y2 y3 y4 y5 y6 y7 y8 : ℕ} (h1 : 1 ≤ x0) (h6 : x0 ≤ 6)
    (u1 : y1 ≤ 2 * x0) (u2 : y2 ≤ 2 * x0) (u3 : y3 ≤ 2 * x0) (u4 : y4 ≤ 2 * x0) (u5 : y5 ≤ 2 * x0)
    (u6 : y6 ≤ 2 * x0) (u7 : y7 ≤ 2 * x0) (u8 : y8 ≤ 2 * x0) :
    288 < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) ∨
      ∃ c, leafOK reds x0 y1 y2 y3 y4 y5 y6 y7 y8
        (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8) c = true := by
  obtain ⟨cs, hm⟩ := exists_block h1 h6 u1
  obtain ⟨c, hc⟩ := chk3all_sound reds x0 y1 _ cs (chk2all_mem reds blocks_ok x0 y1 cs hm) y2
    (mem_rngN.mpr u2)
  exact chk3_sound hc y3 y4 y5 y6 y7 y8 u3 u4 u5 u6 u7 u8

/-! ### The homomorphisms to the whole numbers modulo `q`

A certificate of the second kind names a number `q` and a remainder `r` modulo `q`. The sequence
`τ_0 = 2`, `τ_1 = r`, `τ_(k+1) = r·τ_k − τ_(k−1)` satisfies `τ_a·τ_b = τ_(a+b) + τ_(a−b)`
(`tauSeq_mul`), which is the rule for the products `t_a·t_b`; if moreover `τ_10 = τ_9` it has
`τ_(19−k) = τ_k` (`tauSeq_fold`), and if `1 + τ_1 + … + τ_9 = 0` then `t_k ↦ τ_k` respects the
rule for the number one. So `phi` below respects sums, products and one (`phi_mul`, `phi_one`):
a number that it sends to zero has no inverse. -/

/-- The sequence `τ_0 = 2`, `τ_1 = r`, `τ_(k+2) = r·τ_(k+1) − τ_k` in a commutative ring. -/
def tauSeq {A : Type*} [CommRing A] (r : A) : ℕ → A
  | 0 => 2
  | 1 => r
  | n + 2 => r * tauSeq r (n + 1) - tauSeq r n

theorem tauSeq_zero {A : Type*} [CommRing A] (r : A) : tauSeq r 0 = 2 := rfl

theorem tauSeq_one {A : Type*} [CommRing A] (r : A) : tauSeq r 1 = r := rfl

theorem tauSeq_add_two {A : Type*} [CommRing A] (r : A) (n : ℕ) :
    tauSeq r (n + 2) = r * tauSeq r (n + 1) - tauSeq r n := rfl

/-- **The rule of the products**: `τ_a · τ_b = τ_(a+b) + τ_(a−b)`, written with `a = d + b`. -/
theorem tauSeq_mul {A : Type*} [CommRing A] (r : A) :
    ∀ b d : ℕ, tauSeq r (d + b) * tauSeq r b = tauSeq r (d + b + b) + tauSeq r d
  | 0, d => by
    change tauSeq r d * 2 = tauSeq r d + tauSeq r d
    ring
  | 1, d => by
    have e : tauSeq r (d + 1 + 1) = r * tauSeq r (d + 1) - tauSeq r d := rfl
    rw [e, tauSeq_one]
    ring
  | b + 2, d => by
    have h1 : tauSeq r (d + (b + 2)) * tauSeq r (b + 1) =
        tauSeq r (d + (b + 2) + (b + 1)) + tauSeq r (d + 1) := by
      have h := tauSeq_mul r (b + 1) (d + 1)
      rw [show d + 1 + (b + 1) = d + (b + 2) by omega] at h
      exact h
    have h0 : tauSeq r (d + (b + 2)) * tauSeq r b =
        tauSeq r (d + (b + 2) + b) + tauSeq r (d + 2) := by
      have h := tauSeq_mul r b (d + 2)
      rw [show d + 2 + b = d + (b + 2) by omega] at h
      exact h
    have e1 : tauSeq r (b + 2) = r * tauSeq r (b + 1) - tauSeq r b := rfl
    have e2 : tauSeq r (d + (b + 2) + (b + 2)) =
        r * tauSeq r (d + (b + 2) + (b + 1)) - tauSeq r (d + (b + 2) + b) := rfl
    have e3 : tauSeq r (d + 2) = r * tauSeq r (d + 1) - tauSeq r d := rfl
    linear_combination tauSeq r (d + (b + 2)) * e1 + r * h1 - h0 - e2 - e3

/-- If the sequence turns round between the ninth and the tenth term, it runs backwards from
there: `τ_(19−k) = τ_k`. -/
theorem tauSeq_fold {A : Type*} [CommRing A] (r : A) (f10 : tauSeq r 10 = tauSeq r 9) :
    tauSeq r 11 = tauSeq r 8 ∧ tauSeq r 12 = tauSeq r 7 ∧ tauSeq r 13 = tauSeq r 6 ∧
      tauSeq r 14 = tauSeq r 5 ∧ tauSeq r 15 = tauSeq r 4 ∧ tauSeq r 16 = tauSeq r 3 ∧
      tauSeq r 17 = tauSeq r 2 ∧ tauSeq r 18 = tauSeq r 1 := by
  have r3 : tauSeq r 3 = r * tauSeq r 2 - tauSeq r 1 := rfl
  have r4 : tauSeq r 4 = r * tauSeq r 3 - tauSeq r 2 := rfl
  have r5 : tauSeq r 5 = r * tauSeq r 4 - tauSeq r 3 := rfl
  have r6 : tauSeq r 6 = r * tauSeq r 5 - tauSeq r 4 := rfl
  have r7 : tauSeq r 7 = r * tauSeq r 6 - tauSeq r 5 := rfl
  have r8 : tauSeq r 8 = r * tauSeq r 7 - tauSeq r 6 := rfl
  have r9 : tauSeq r 9 = r * tauSeq r 8 - tauSeq r 7 := rfl
  have r10 : tauSeq r 10 = r * tauSeq r 9 - tauSeq r 8 := rfl
  have r11 : tauSeq r 11 = r * tauSeq r 10 - tauSeq r 9 := rfl
  have r12 : tauSeq r 12 = r * tauSeq r 11 - tauSeq r 10 := rfl
  have r13 : tauSeq r 13 = r * tauSeq r 12 - tauSeq r 11 := rfl
  have r14 : tauSeq r 14 = r * tauSeq r 13 - tauSeq r 12 := rfl
  have r15 : tauSeq r 15 = r * tauSeq r 14 - tauSeq r 13 := rfl
  have r16 : tauSeq r 16 = r * tauSeq r 15 - tauSeq r 14 := rfl
  have r17 : tauSeq r 17 = r * tauSeq r 16 - tauSeq r 15 := rfl
  have r18 : tauSeq r 18 = r * tauSeq r 17 - tauSeq r 16 := rfl
  have f11 : tauSeq r 11 = tauSeq r 8 := by linear_combination r11 - r10 + r * f10 + f10
  have f12 : tauSeq r 12 = tauSeq r 7 := by linear_combination r12 - r9 + r * f11 - f10
  have f13 : tauSeq r 13 = tauSeq r 6 := by linear_combination r13 - r8 + r * f12 - f11
  have f14 : tauSeq r 14 = tauSeq r 5 := by linear_combination r14 - r7 + r * f13 - f12
  have f15 : tauSeq r 15 = tauSeq r 4 := by linear_combination r15 - r6 + r * f14 - f13
  have f16 : tauSeq r 16 = tauSeq r 3 := by linear_combination r16 - r5 + r * f15 - f14
  have f17 : tauSeq r 17 = tauSeq r 2 := by linear_combination r17 - r4 + r * f16 - f15
  have f18 : tauSeq r 18 = tauSeq r 1 := by linear_combination r18 - r3 + r * f17 - f16
  exact ⟨f11, f12, f13, f14, f15, f16, f17, f18⟩

/-- The map `t_k ↦ τ k` on the nine components, which belong to
`t₁, t₂, t₄, t₈, t₃, t₆, t₇, t₅, t₉` in this order. -/
def phi {A : Type*} [CommRing A] (τ : ℕ → A) (x : R9) : A :=
  x.x0 * τ 1 + x.x1 * τ 2 + x.x2 * τ 4 + x.x3 * τ 8 + x.x4 * τ 3 + x.x5 * τ 6 + x.x6 * τ 7 +
    x.x7 * τ 5 + x.x8 * τ 9

/-- `phi` sends one to one, because one is `−t₁ − … − t₉`. -/
theorem phi_one {A : Type*} [CommRing A] (τ : ℕ → A)
    (hsum : 1 + τ 1 + τ 2 + τ 3 + τ 4 + τ 5 + τ 6 + τ 7 + τ 8 + τ 9 = 0) : phi τ 1 = 1 := by
  simp only [phi, one_x0, one_x1, one_x2, one_x3, one_x4, one_x5, one_x6, one_x7, one_x8]
  push_cast
  linear_combination -hsum

/-- **`phi` respects products.** The difference `phi (x * y) − phi x * phi y` is a combination,
with the products of a component of `x` and a component of `y` as coefficients, of the 45
relations `τ_a·τ_b = τ_(a+b) + τ_(b−a)` (`1 ≤ a ≤ b ≤ 9`), of the relations `τ_k = τ_(19−k)`,
of `τ_0 = 2` and of `1 + τ_1 + … + τ_9 = 0`. -/
theorem phi_mul {A : Type*} [CommRing A] (τ : ℕ → A) (h0 : τ 0 = 2)
    (hmul : ∀ b d : ℕ, τ (d + b) * τ b = τ (d + b + b) + τ d)
    (f10 : τ 10 = τ 9) (f11 : τ 11 = τ 8) (f12 : τ 12 = τ 7) (f13 : τ 13 = τ 6)
    (f14 : τ 14 = τ 5) (f15 : τ 15 = τ 4) (f16 : τ 16 = τ 3) (f17 : τ 17 = τ 2)
    (f18 : τ 18 = τ 1)
    (hsum : 1 + τ 1 + τ 2 + τ 3 + τ 4 + τ 5 + τ 6 + τ 7 + τ 8 + τ 9 = 0) (x y : R9) :
    phi τ (x * y) = phi τ x * phi τ y := by
  have m1_1 : τ 1 * τ 1 = τ 2 + τ 0 := hmul 1 0
  have m1_2 : τ 2 * τ 1 = τ 3 + τ 1 := hmul 1 1
  have m1_3 : τ 3 * τ 1 = τ 4 + τ 2 := hmul 1 2
  have m1_4 : τ 4 * τ 1 = τ 5 + τ 3 := hmul 1 3
  have m1_5 : τ 5 * τ 1 = τ 6 + τ 4 := hmul 1 4
  have m1_6 : τ 6 * τ 1 = τ 7 + τ 5 := hmul 1 5
  have m1_7 : τ 7 * τ 1 = τ 8 + τ 6 := hmul 1 6
  have m1_8 : τ 8 * τ 1 = τ 9 + τ 7 := hmul 1 7
  have m1_9 : τ 9 * τ 1 = τ 10 + τ 8 := hmul 1 8
  have m2_2 : τ 2 * τ 2 = τ 4 + τ 0 := hmul 2 0
  have m2_3 : τ 3 * τ 2 = τ 5 + τ 1 := hmul 2 1
  have m2_4 : τ 4 * τ 2 = τ 6 + τ 2 := hmul 2 2
  have m2_5 : τ 5 * τ 2 = τ 7 + τ 3 := hmul 2 3
  have m2_6 : τ 6 * τ 2 = τ 8 + τ 4 := hmul 2 4
  have m2_7 : τ 7 * τ 2 = τ 9 + τ 5 := hmul 2 5
  have m2_8 : τ 8 * τ 2 = τ 10 + τ 6 := hmul 2 6
  have m2_9 : τ 9 * τ 2 = τ 11 + τ 7 := hmul 2 7
  have m3_3 : τ 3 * τ 3 = τ 6 + τ 0 := hmul 3 0
  have m3_4 : τ 4 * τ 3 = τ 7 + τ 1 := hmul 3 1
  have m3_5 : τ 5 * τ 3 = τ 8 + τ 2 := hmul 3 2
  have m3_6 : τ 6 * τ 3 = τ 9 + τ 3 := hmul 3 3
  have m3_7 : τ 7 * τ 3 = τ 10 + τ 4 := hmul 3 4
  have m3_8 : τ 8 * τ 3 = τ 11 + τ 5 := hmul 3 5
  have m3_9 : τ 9 * τ 3 = τ 12 + τ 6 := hmul 3 6
  have m4_4 : τ 4 * τ 4 = τ 8 + τ 0 := hmul 4 0
  have m4_5 : τ 5 * τ 4 = τ 9 + τ 1 := hmul 4 1
  have m4_6 : τ 6 * τ 4 = τ 10 + τ 2 := hmul 4 2
  have m4_7 : τ 7 * τ 4 = τ 11 + τ 3 := hmul 4 3
  have m4_8 : τ 8 * τ 4 = τ 12 + τ 4 := hmul 4 4
  have m4_9 : τ 9 * τ 4 = τ 13 + τ 5 := hmul 4 5
  have m5_5 : τ 5 * τ 5 = τ 10 + τ 0 := hmul 5 0
  have m5_6 : τ 6 * τ 5 = τ 11 + τ 1 := hmul 5 1
  have m5_7 : τ 7 * τ 5 = τ 12 + τ 2 := hmul 5 2
  have m5_8 : τ 8 * τ 5 = τ 13 + τ 3 := hmul 5 3
  have m5_9 : τ 9 * τ 5 = τ 14 + τ 4 := hmul 5 4
  have m6_6 : τ 6 * τ 6 = τ 12 + τ 0 := hmul 6 0
  have m6_7 : τ 7 * τ 6 = τ 13 + τ 1 := hmul 6 1
  have m6_8 : τ 8 * τ 6 = τ 14 + τ 2 := hmul 6 2
  have m6_9 : τ 9 * τ 6 = τ 15 + τ 3 := hmul 6 3
  have m7_7 : τ 7 * τ 7 = τ 14 + τ 0 := hmul 7 0
  have m7_8 : τ 8 * τ 7 = τ 15 + τ 1 := hmul 7 1
  have m7_9 : τ 9 * τ 7 = τ 16 + τ 2 := hmul 7 2
  have m8_8 : τ 8 * τ 8 = τ 16 + τ 0 := hmul 8 0
  have m8_9 : τ 9 * τ 8 = τ 17 + τ 1 := hmul 8 1
  have m9_9 : τ 9 * τ 9 = τ 18 + τ 0 := hmul 9 0
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := x
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := y
  simp only [phi, mul_x0, mul_x1, mul_x2, mul_x3, mul_x4, mul_x5, mul_x6, mul_x7, mul_x8]
  push_cast
  generalize ((a0 : ℤ) : A) = p0
  generalize ((a1 : ℤ) : A) = p1
  generalize ((a2 : ℤ) : A) = p2
  generalize ((a3 : ℤ) : A) = p3
  generalize ((a4 : ℤ) : A) = p4
  generalize ((a5 : ℤ) : A) = p5
  generalize ((a6 : ℤ) : A) = p6
  generalize ((a7 : ℤ) : A) = p7
  generalize ((a8 : ℤ) : A) = p8
  generalize ((b0 : ℤ) : A) = q0
  generalize ((b1 : ℤ) : A) = q1
  generalize ((b2 : ℤ) : A) = q2
  generalize ((b3 : ℤ) : A) = q3
  generalize ((b4 : ℤ) : A) = q4
  generalize ((b5 : ℤ) : A) = q5
  generalize ((b6 : ℤ) : A) = q6
  generalize ((b7 : ℤ) : A) = q7
  generalize ((b8 : ℤ) : A) = q8
  linear_combination -p0 * q0 * m1_1 - (p0 * q1 + p1 * q0) * m1_2 - (p0 * q4 + p4 * q0) * m1_3 -
    (p0 * q2 + p2 * q0) * m1_4 - (p0 * q7 + p7 * q0) * m1_5 - (p0 * q5 + p5 * q0) * m1_6 -
    (p0 * q6 + p6 * q0) * m1_7 - (p0 * q3 + p3 * q0) * m1_8 - (p0 * q8 + p8 * q0) * m1_9 -
    p1 * q1 * m2_2 - (p1 * q4 + p4 * q1) * m2_3 - (p1 * q2 + p2 * q1) * m2_4 - (p1 * q7 +
    p7 * q1) * m2_5 - (p1 * q5 + p5 * q1) * m2_6 - (p1 * q6 + p6 * q1) * m2_7 - (p1 * q3 +
    p3 * q1) * m2_8 - (p1 * q8 + p8 * q1) * m2_9 - p4 * q4 * m3_3 - (p4 * q2 + p2 * q4) * m3_4 -
    (p4 * q7 + p7 * q4) * m3_5 - (p4 * q5 + p5 * q4) * m3_6 - (p4 * q6 + p6 * q4) * m3_7 -
    (p4 * q3 + p3 * q4) * m3_8 - (p4 * q8 + p8 * q4) * m3_9 - p2 * q2 * m4_4 - (p2 * q7 +
    p7 * q2) * m4_5 - (p2 * q5 + p5 * q2) * m4_6 - (p2 * q6 + p6 * q2) * m4_7 - (p2 * q3 +
    p3 * q2) * m4_8 - (p2 * q8 + p8 * q2) * m4_9 - p7 * q7 * m5_5 - (p7 * q5 + p5 * q7) * m5_6 -
    (p7 * q6 + p6 * q7) * m5_7 - (p7 * q3 + p3 * q7) * m5_8 - (p7 * q8 + p8 * q7) * m5_9 -
    p5 * q5 * m6_6 - (p5 * q6 + p6 * q5) * m6_7 - (p5 * q3 + p3 * q5) * m6_8 - (p5 * q8 +
    p8 * q5) * m6_9 - p6 * q6 * m7_7 - (p6 * q3 + p3 * q6) * m7_8 - (p6 * q8 + p8 * q6) * m7_9 -
    p3 * q3 * m8_8 - (p3 * q8 + p8 * q3) * m8_9 - p8 * q8 * m9_9 - (p0 * q8 + p1 * q3 + p2 * q5 +
    p3 * q1 + p4 * q6 + p5 * q2 + p6 * q4 + p7 * q7 + p8 * q0) * f10 - (p1 * q8 + p2 * q6 +
    p3 * q4 + p4 * q3 + p5 * q7 + p6 * q2 + p7 * q5 + p8 * q1) * f11 - (p2 * q3 + p3 * q2 +
    p4 * q8 + p5 * q5 + p6 * q7 + p7 * q6 + p8 * q4) * f12 - (p2 * q8 + p3 * q7 + p5 * q6 +
    p6 * q5 + p7 * q3 + p8 * q2) * f13 - (p3 * q5 + p5 * q3 + p6 * q6 + p7 * q8 + p8 * q7) * f14 -
    (p3 * q6 + p5 * q8 + p6 * q3 + p8 * q5) * f15 - (p3 * q3 + p6 * q8 + p8 * q6) * f16 - (p3 * q8 +
    p8 * q3) * f17 - (p8 * q8) * f18 - 2 * (p0 * q0 + p1 * q1 + p2 * q2 + p3 * q3 + p4 * q4 +
    p5 * q5 + p6 * q6 + p7 * q7 + p8 * q8) * hsum - (p0 * q0 + p1 * q1 + p2 * q2 + p3 * q3 +
    p4 * q4 + p5 * q5 + p6 * q6 + p7 * q7 + p8 * q8) * h0
/-- The remainder that `taus` computes is the next term of the recurrence modulo `q`: the
subtraction of natural numbers is right because `a ≤ q`. -/
theorem step_cast {q r a b : ℕ} (ha : a ≤ q) :
    (((r * b + q - a) % q : ℕ) : ZMod q) = (r : ZMod q) * b - a := by
  rw [ZMod.natCast_mod, Nat.cast_sub (ha.trans (Nat.le_add_left q (r * b))), Nat.cast_add,
    Nat.cast_mul, ZMod.natCast_self, add_zero]

/-- **The list that `taus` computes is the sequence modulo `q`**: started from two consecutive
terms `a`, `b` (as natural numbers at most `q`), it gives the following terms. -/
theorem taus_cast {q : ℕ} (hq : 0 < q) (r : ℕ) : ∀ (n k a b : ℕ), a ≤ q → b ≤ q →
    (a : ZMod q) = tauSeq (r : ZMod q) k → (b : ZMod q) = tauSeq (r : ZMod q) (k + 1) →
    (taus q r n a b).map (Nat.cast : ℕ → ZMod q) =
      (List.range' (k + 1) n).map (tauSeq (r : ZMod q))
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, k, a, b, ha, hb, ea, eb => by
    have e : (((r * b + q - a) % q : ℕ) : ZMod q) = tauSeq (r : ZMod q) (k + 1 + 1) := by
      rw [step_cast ha, ea, eb]
      rfl
    rw [taus, List.map_cons, List.range'_succ, List.map_cons, eb,
      taus_cast hq r n (k + 1) b _ hb (Nat.mod_lt _ hq).le eb e]

theorem taus_ten (q r : ℕ) :
    ∃ t2 t3 t4 t5 t6 t7 t8 t9 t10 : ℕ, taus q r 10 2 r = [r, t2, t3, t4, t5, t6, t7, t8, t9, t10] :=
  ⟨_, _, _, _, _, _, _, _, _, rfl⟩

/-- **A number with a certificate of the second kind has no inverse**: it is sent to zero by a
map to the whole numbers modulo `q` that respects products and sends one to one, and
`0 ≠ 1` modulo `q`. -/
theorem not_isUnit_of_homOK {q r x0 y1 y2 y3 y4 y5 y6 y7 y8 : ℕ}
    (h : homOK q r x0 y1 y2 y3 y4 y5 y6 y7 y8 = true) :
    ¬IsUnit (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) := by
  unfold homOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hq, hr⟩, h⟩ := h
  obtain ⟨t2, t3, t4, t5, t6, t7, t8, t9, t10, hl⟩ := taus_ten q r
  rw [hl] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h109, hs⟩, hz⟩ := h
  have hc := taus_cast (by omega : 0 < q) r 10 0 2 r (by omega) (by omega) Nat.cast_ofNat rfl
  rw [hl] at hc
  have hc' : [(r : ZMod q), (t2 : ZMod q), (t3 : ZMod q), (t4 : ZMod q), (t5 : ZMod q),
      (t6 : ZMod q), (t7 : ZMod q), (t8 : ZMod q), (t9 : ZMod q), (t10 : ZMod q)] =
      [tauSeq (r : ZMod q) 1, tauSeq (r : ZMod q) 2, tauSeq (r : ZMod q) 3,
        tauSeq (r : ZMod q) 4, tauSeq (r : ZMod q) 5, tauSeq (r : ZMod q) 6,
        tauSeq (r : ZMod q) 7, tauSeq (r : ZMod q) 8, tauSeq (r : ZMod q) 9,
        tauSeq (r : ZMod q) 10] := hc
  simp only [List.cons.injEq, and_true] at hc'
  obtain ⟨-, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hc'
  have c1 : (r : ZMod q) = tauSeq (r : ZMod q) 1 := rfl
  have f10 : tauSeq (r : ZMod q) 10 = tauSeq (r : ZMod q) 9 := by rw [← c10, ← c9, h109]
  obtain ⟨f11, f12, f13, f14, f15, f16, f17, f18⟩ := tauSeq_fold (r : ZMod q) f10
  have hsum : 1 + tauSeq (r : ZMod q) 1 + tauSeq (r : ZMod q) 2 + tauSeq (r : ZMod q) 3 +
      tauSeq (r : ZMod q) 4 + tauSeq (r : ZMod q) 5 + tauSeq (r : ZMod q) 6 +
      tauSeq (r : ZMod q) 7 + tauSeq (r : ZMod q) 8 + tauSeq (r : ZMod q) 9 = 0 := by
    have hs' := (ZMod.natCast_eq_zero_iff _ q).mpr (Nat.dvd_of_mod_eq_zero hs)
    push_cast at hs'
    linear_combination hs' - c1 - c2 - c3 - c4 - c5 - c6 - c7 - c8 - c9
  have hzero : phi (tauSeq (r : ZMod q)) (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) = 0 := by
    have hz' := (ZMod.natCast_eq_zero_iff _ q).mpr (Nat.dvd_of_mod_eq_zero hz)
    push_cast at hz'
    simp only [phi, toR]
    push_cast
    linear_combination hz' - 2 * (x0 : ZMod q) * c1 - (y1 : ZMod q) * c2 - (y2 : ZMod q) * c4 -
      (y3 : ZMod q) * c8 - (y4 : ZMod q) * c3 - (y5 : ZMod q) * c6 - (y6 : ZMod q) * c7 -
      (y7 : ZMod q) * c5 - (y8 : ZMod q) * c9 - (x0 : ZMod q) * hsum
  rintro ⟨u, hu⟩
  have h1 : phi (tauSeq (r : ZMod q)) ((u : R9) * ((u⁻¹ : R9ˣ) : R9)) = 1 := by
    rw [Units.mul_inv]
    exact phi_one _ hsum
  rw [phi_mul _ (tauSeq_zero _) (tauSeq_mul _) f10 f11 f12 f13 f14 f15 f16 f17 f18 hsum, hu, hzero,
    zero_mul] at h1
  have h2 : ((1 : ℕ) : ZMod q) = 0 := by rw [Nat.cast_one]; exact h1.symm
  have h3 := (ZMod.natCast_eq_zero_iff 1 q).mp h2
  have h4 := Nat.le_of_dvd Nat.one_pos h3
  omega

/-! ### What a certificate means -/

/-- Kind 0: 19 divides the sum of the components, so the number is a multiple of `μ`, whose
norm is 19. -/
theorem not_isUnit_of_sum {x0 y1 y2 y3 y4 y5 y6 y7 y8 : ℕ}
    (h : ((2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + 10 * x0) % 19 == 0) = true) :
    ¬IsUnit (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) := by
  intro hu
  have h1 : (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + 10 * x0) % 19 = 0 :=
    beq_iff_eq.mp h
  have h19 : (19 : ℤ) ∣ sumc (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) := by
    simp only [sumc, toR]
    omega
  have hN := Nm_dvd ((μ_dvd_iff _).mpr h19)
  rw [Nm_μ] at hN
  rcases (isUnit_iff_Nm _).mp hu with h2 | h2 <;> rw [h2] at hN <;> omega

/-- A multiple of a whole number `m ≥ 2` has no inverse: its norm is a multiple of `m`. -/
theorem not_isUnit_of_intCast_dvd {m : ℤ} (hm : 2 ≤ m) {x : R9} (h : (m : R9) ∣ x) :
    ¬IsUnit x := by
  intro hu
  have hN := Nm_dvd h
  rw [Nm_intCast] at hN
  have h1 : m ∣ Nm x := dvd_trans (dvd_pow_self m (by omega)) hN
  rcases (isUnit_iff_Nm _).mp hu with h2 | h2 <;> rw [h2] at h1
  · have := Int.le_of_dvd (by omega) h1
    omega
  · have := Int.le_of_dvd (by omega) ((Int.dvd_neg).mp h1)
    omega

theorem dvd_of_dvdOff {m x0 y : ℕ} (h0 : x0 % m = 0) (h : dvdOff m x0 y = true) :
    (m : ℤ) ∣ (y : ℤ) - x0 := by
  have h1 : m ∣ y + (m - 1) * x0 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
  have h2 : m ∣ x0 := Nat.dvd_of_mod_eq_zero h0
  have h3 : m ∣ y := (Nat.dvd_add_left (dvd_mul_of_dvd_right h2 _)).mp h1
  exact dvd_sub (Int.natCast_dvd_natCast.mpr h3) (Int.natCast_dvd_natCast.mpr h2)

/-- Kind 3: a whole number `m ≥ 2` divides every component. -/
theorem not_isUnit_of_dvdOff {m x0 y1 y2 y3 y4 y5 y6 y7 y8 : ℕ}
    (h : (decide (2 ≤ m) && x0 % m == 0 && dvdOff m x0 y1 && dvdOff m x0 y2 &&
      dvdOff m x0 y3 && dvdOff m x0 y4 && dvdOff m x0 y5 && dvdOff m x0 y6 && dvdOff m x0 y7 &&
      dvdOff m x0 y8) = true) :
    ¬IsUnit (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, h0⟩, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩ := h
  refine not_isUnit_of_intCast_dvd (m := (m : ℤ)) (by omega) ((intCast_dvd_iff _ _).mpr ?_)
  exact ⟨Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0), dvd_of_dvdOff h0 d1,
    dvd_of_dvdOff h0 d2, dvd_of_dvdOff h0 d3, dvd_of_dvdOff h0 d4, dvd_of_dvdOff h0 d5,
    dvd_of_dvdOff h0 d6, dvd_of_dvdOff h0 d7, dvd_of_dvdOff h0 d8⟩

/-- Kind 4: the norm is not `±1`. -/
theorem not_isUnit_of_nmf {x : R9} (h : ((nmf x).natAbs != 1) = true) : ¬IsUnit x := by
  intro hu
  rw [bne_iff_ne, ← Nm_eq_nmf] at h
  rcases (isUnit_iff_Nm _).mp hu with h1 | h1 <;> rw [h1] at h <;> exact h rfl

/-- **What a certificate means**: the number has no inverse, or one of the reducers makes it
smaller, or it is `(1, …, 1)`, that is `−1`. -/
theorem leaf_sound {rs : List R9} {x0 y1 y2 y3 y4 y5 y6 y7 y8 c : ℕ}
    (h : leafOK rs x0 y1 y2 y3 y4 y5 y6 y7 y8 (2 * x0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8) c =
      true) :
    ¬IsUnit (toR x0 y1 y2 y3 y4 y5 y6 y7 y8) ∨
      (∃ s ∈ rs, T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8 * s) < T (toR x0 y1 y2 y3 y4 y5 y6 y7 y8)) ∨
      toR x0 y1 y2 y3 y4 y5 y6 y7 y8 = ⟨1, 1, 1, 1, 1, 1, 1, 1, 1⟩ := by
  unfold leafOK at h
  split_ifs at h
  · exact Or.inl (not_isUnit_of_sum h)
  · exact Or.inl (not_isUnit_of_homOK h)
  · split at h
    · rename_i s hs
      exact Or.inr (Or.inl ⟨s, List.mem_of_getElem? hs, of_decide_eq_true h⟩)
    · exact absurd h Bool.false_ne_true
  · exact Or.inl (not_isUnit_of_dvdOff h)
  · exact Or.inl (not_isUnit_of_nmf h)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    exact Or.inr (Or.inr (by decide))

/-! ### The canonical numbers with `T ≤ 288` -/

/-- The first component is bounded by the trace form (`T_lower` with one component fixed). -/
theorem nineteen_sq_x0_le (x : R9) : 19 * (x.x0 * x.x0) ≤ 3 * T x := by
  have h := T_lower (k1 := 3) (m := 8) (s := x.x0) (q := x.x0 * x.x0) (by omega)
    (by omega) (by omega) (cs8 x.x1 x.x2 x.x3 x.x4 x.x5 x.x6 x.x7 x.x8)
  have e : T x = 19 * (x.x0 * x.x0 + (x.x1 * x.x1 + x.x2 * x.x2 + x.x3 * x.x3 + x.x4 * x.x4 +
      x.x5 * x.x5 + x.x6 * x.x6 + x.x7 * x.x7 + x.x8 * x.x8)) -
      2 * ((x.x0 + (x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7 + x.x8)) *
        (x.x0 + (x.x1 + x.x2 + x.x3 + x.x4 + x.x5 + x.x6 + x.x7 + x.x8))) := by
    simp only [T]
    ring
  rw [e]
  linarith

/-- A number is *canonical* if its first component is the largest in absolute value and is not
negative. -/
def Canon (x : R9) : Prop :=
  (-x.x0 ≤ x.x1 ∧ x.x1 ≤ x.x0) ∧ (-x.x0 ≤ x.x2 ∧ x.x2 ≤ x.x0) ∧ (-x.x0 ≤ x.x3 ∧ x.x3 ≤ x.x0) ∧
    (-x.x0 ≤ x.x4 ∧ x.x4 ≤ x.x0) ∧ (-x.x0 ≤ x.x5 ∧ x.x5 ≤ x.x0) ∧ (-x.x0 ≤ x.x6 ∧ x.x6 ≤ x.x0) ∧
    (-x.x0 ≤ x.x7 ∧ x.x7 ≤ x.x0) ∧ (-x.x0 ≤ x.x8 ∧ x.x8 ≤ x.x0)

/-- **The canonical numbers with `T ≤ 288`**: one with an inverse is `(1, …, 1)`, that is `−1`,
or one of the reducers makes it smaller. -/
theorem canon_small {x : R9} (hc : Canon x) (hu : IsUnit x) (hT : T x ≤ 288) :
    x = ⟨1, 1, 1, 1, 1, 1, 1, 1, 1⟩ ∨ ∃ s ∈ reds, T (x * s) < T x := by
  have hsq := nineteen_sq_x0_le x
  have h0 : x ≠ 0 := by
    rintro rfl
    exact not_isUnit_zero hu
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8⟩ := x
  obtain ⟨⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l4, u4⟩, ⟨l5, u5⟩, ⟨l6, u6⟩, ⟨l7, u7⟩, ⟨l8, u8⟩⟩ := hc
  simp only at l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 l7 u7 l8 u8 hsq
  have h1 : 1 ≤ x0 := by
    by_contra hlt
    apply h0
    ext <;> simp only [zero_x0, zero_x1, zero_x2, zero_x3, zero_x4, zero_x5, zero_x6, zero_x7,
      zero_x8] <;> omega
  have h6 : x0 ≤ 6 := by
    by_contra hgt
    have h7 : 7 ≤ x0 := by omega
    nlinarith
  have e : (⟨x0, x1, x2, x3, x4, x5, x6, x7, x8⟩ : R9) =
      toR x0.toNat (x1 + x0).toNat (x2 + x0).toNat (x3 + x0).toNat (x4 + x0).toNat
        (x5 + x0).toNat (x6 + x0).toNat (x7 + x0).toNat (x8 + x0).toNat := by
    ext <;> simp only [toR] <;> omega
  rw [e] at hu hT ⊢
  rcases search_sound (x0 := x0.toNat) (y1 := (x1 + x0).toNat) (y2 := (x2 + x0).toNat)
      (y3 := (x3 + x0).toNat) (y4 := (x4 + x0).toNat) (y5 := (x5 + x0).toNat)
      (y6 := (x6 + x0).toNat) (y7 := (x7 + x0).toNat) (y8 := (x8 + x0).toNat)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) with hbig | ⟨c, hc⟩
  · exact absurd hbig (not_lt.mpr hT)
  · rcases leaf_sound hc with hn | hr | h1
    · exact absurd hu hn
    · exact Or.inr hr
    · exact Or.inl h1

/-- Every element of `reds` is the value of a standard unit. -/
theorem good_of_mem_reds {s : R9} (hs : s ∈ reds) : Good s := by
  rw [← reds_eq, List.mem_map] at hs
  obtain ⟨e, he, rfl⟩ := hs
  exact exists_isStd_of_entryOK (entryOK_of_mem redEntries_ok e he)

/-! ### Every number has a canonical form -/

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

/-- Nine conjugations come round, on the units too. -/
theorem shU_nine (u : R9ˣ) : shU (shU (shU (shU (shU (shU (shU (shU (shU u)))))))) = u :=
  Units.ext (sh_nine (u : R9))

/-- **Reduction to the canonical numbers.** A property of units that passes from the conjugate
of a unit to the unit and from the negative of a unit to the unit holds for all units, if it
holds for the canonical ones: some conjugate of a number, or the negative of one, is canonical
(bring a component of largest absolute value to the front). -/
theorem canon_induction {P : R9ˣ → Prop} (hsh : ∀ u, P (shU u) → P u) (hneg : ∀ u, P (-u) → P u)
    (hcan : ∀ u : R9ˣ, Canon (u : R9) → P u) (u : R9ˣ) : P u := by
  have hdom : ∀ y : R9ˣ, ((y : R9).x1.natAbs ≤ (y : R9).x0.natAbs ∧
      (y : R9).x2.natAbs ≤ (y : R9).x0.natAbs ∧ (y : R9).x3.natAbs ≤ (y : R9).x0.natAbs ∧
      (y : R9).x4.natAbs ≤ (y : R9).x0.natAbs ∧ (y : R9).x5.natAbs ≤ (y : R9).x0.natAbs ∧
      (y : R9).x6.natAbs ≤ (y : R9).x0.natAbs ∧ (y : R9).x7.natAbs ≤ (y : R9).x0.natAbs ∧
      (y : R9).x8.natAbs ≤ (y : R9).x0.natAbs) → P y := by
    rintro y ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩
    rcases le_total 0 (y : R9).x0 with hs | hs
    · exact hcan y ⟨canon_aux d1 hs, canon_aux d2 hs, canon_aux d3 hs, canon_aux d4 hs,
        canon_aux d5 hs, canon_aux d6 hs, canon_aux d7 hs, canon_aux d8 hs⟩
    · exact hneg y (hcan (-y) ⟨canon_aux_neg d1 hs, canon_aux_neg d2 hs, canon_aux_neg d3 hs,
        canon_aux_neg d4 hs, canon_aux_neg d5 hs, canon_aux_neg d6 hs, canon_aux_neg d7 hs,
        canon_aux_neg d8 hs⟩)
  obtain ⟨c, hc, hmax⟩ := exists_max_list [(u : R9).x0.natAbs, (u : R9).x1.natAbs,
    (u : R9).x2.natAbs, (u : R9).x3.natAbs, (u : R9).x4.natAbs, (u : R9).x5.natAbs,
    (u : R9).x6.natAbs, (u : R9).x7.natAbs, (u : R9).x8.natAbs] (List.cons_ne_nil _ _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hmax
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8⟩ := hmax
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdom u ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩
  · have h : P (shU (shU (shU (shU (shU (shU (shU (shU u)))))))) :=
      hdom _ ⟨m2, m3, m4, m5, m6, m7, m8, m0⟩
    exact hsh _ (hsh _ (hsh _ (hsh _ (hsh _ (hsh _ (hsh _ (hsh _ h)))))))
  · have h : P (shU (shU (shU (shU (shU (shU (shU u))))))) :=
      hdom _ ⟨m3, m4, m5, m6, m7, m8, m0, m1⟩
    exact hsh _ (hsh _ (hsh _ (hsh _ (hsh _ (hsh _ (hsh _ h))))))
  · have h : P (shU (shU (shU (shU (shU (shU u)))))) :=
      hdom _ ⟨m4, m5, m6, m7, m8, m0, m1, m2⟩
    exact hsh _ (hsh _ (hsh _ (hsh _ (hsh _ (hsh _ h)))))
  · have h : P (shU (shU (shU (shU (shU u))))) :=
      hdom _ ⟨m5, m6, m7, m8, m0, m1, m2, m3⟩
    exact hsh _ (hsh _ (hsh _ (hsh _ (hsh _ h))))
  · have h : P (shU (shU (shU (shU u)))) :=
      hdom _ ⟨m6, m7, m8, m0, m1, m2, m3, m4⟩
    exact hsh _ (hsh _ (hsh _ (hsh _ h)))
  · have h : P (shU (shU (shU u))) :=
      hdom _ ⟨m7, m8, m0, m1, m2, m3, m4, m5⟩
    exact hsh _ (hsh _ (hsh _ h))
  · have h : P (shU (shU u)) :=
      hdom _ ⟨m8, m0, m1, m2, m3, m4, m5, m6⟩
    exact hsh _ (hsh _ h)
  · have h : P (shU u) :=
      hdom _ ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩
    exact hsh _ h

/-- A unit is standard if its conjugate is (eight more conjugations come round). -/
theorem isStd_of_shU {u : R9ˣ} (h : IsStd (shU u)) : IsStd u := by
  have h8 := isStd_shU (isStd_shU (isStd_shU (isStd_shU (isStd_shU (isStd_shU (isStd_shU
    (isStd_shU h)))))))
  rwa [shU_nine] at h8

theorem isStd_of_neg {u : R9ˣ} (h : IsStd (-u)) : IsStd u := by
  have h' := isStd_neg h
  rwa [neg_neg] at h'

theorem val_neg_one : ((-1 : R9ˣ) : R9) = ⟨1, 1, 1, 1, 1, 1, 1, 1, 1⟩ := by
  rw [Units.val_neg, Units.val_one]
  decide

/-! ### All units -/

/-- The induction: units with `T ≤ n`. A unit with `T ≤ 288` is brought to its canonical form,
which is `−1` or is made smaller by a reducer; a unit with `T > 288` is made smaller by one of
the 72 reducing units of the identity, or its inverse has `T ≤ 288`. -/
theorem isStd_aux (n : ℕ) : ∀ u : R9ˣ, T (u : R9) ≤ n → IsStd u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- a unit that a standard unit makes smaller
    have step : ∀ (u w : R9ˣ), T (u : R9) ≤ n → IsStd w → T ((u : R9) * (w : R9)) < T (u : R9) →
        IsStd u := by
      intro u w hu hw hlt
      have hnn := T_nonneg ((u : R9) * (w : R9))
      have h' : IsStd (u * w) := ih (T ((u : R9) * (w : R9))).toNat (by omega) (u * w)
        (by rw [Units.val_mul]; omega)
      have e : u = u * w * w⁻¹ := (mul_inv_cancel_right u _).symm
      rw [e]
      exact isStd_mul h' (isStd_inv hw)
    intro u h
    by_cases hs : T (u : R9) ≤ 288
    · revert h hs
      refine canon_induction (P := fun u => T (u : R9) ≤ n → T (u : R9) ≤ 288 → IsStd u)
        ?_ ?_ ?_ u
      · intro u hP h hs
        rw [← T_sh] at h hs
        exact isStd_of_shU (hP h hs)
      · intro u hP h hs
        rw [← T_neg] at h hs
        exact isStd_of_neg (hP h hs)
      · intro u hc h hs
        rcases canon_small hc u.isUnit hs with h1 | ⟨s, hs', hlt⟩
        · have e : u = -1 := Units.ext (by rw [h1, val_neg_one])
          rw [e]
          exact isStd_neg_one
        · obtain ⟨w, hw, rfl⟩ := good_of_mem_reds hs'
          exact step u w h hw hlt
    · by_cases hr : ∃ t ∈ redTab, T ((u : R9) * t.x) < T (u : R9)
      · obtain ⟨t, ht, hlt⟩ := hr
        obtain ⟨w, hw, hx⟩ := exists_isStd_of_entryOK (entryOK_of_mem redTab_ok t ht)
        rw [← hx] at hlt
        exact step u w h hw hlt
      · have hr' : ∀ t ∈ redTab, T (u : R9) ≤ T ((u : R9) * t.x) := fun t ht =>
          not_lt.mp fun hlt => hr ⟨t, ht, hlt⟩
        rcases small_or_small u.mul_inv hr' with hs' | hs'
        · exact absurd hs' hs
        · have h3 := isStd_inv (ih 288 (by omega) u⁻¹ hs')
          rwa [inv_inv] at h3

/-- **Every number with an inverse is
`± η₂^a₂ · η₃^a₃ · η₄^a₄ · η₅^a₅ · η₆^a₆ · η₇^a₇ · η₈^a₈ · η₉^a₉`.** -/
theorem unit_eq (u : R9ˣ) : IsStd u :=
  isStd_aux (T (u : R9)).toNat u (by have := T_nonneg (u : R9); omega)

end Fermat.Nineteen.Nine

#print axioms Fermat.Nineteen.Nine.unit_eq
