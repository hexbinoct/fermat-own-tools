import Mathlib

/-!
# Reconstruction: the lemma a general descent would rest on is not a general principle

The descent for cubes rests on:

  if `a² + 3b²` is a cube and `a, b` are coprime, then `(a, b)` is the cube of a pair,

where pairs multiply like numbers `a + b√-3`. The same lemma for `a² + ab − b²` and fifth powers
is `Fermat.key_lemma` (true, proved in `Five/Golden.lean`). It reads like a fact about forms in
general. It is not: this file exhibits forms for which it is false, with the smallest
counterexamples, checked from first principles.

The test is the norm identity: the `e`-th power of a pair `(u, v)` has value `(u² + Nv²)^e`.
So if `a² + Nb² = c^e` and `(a, b) = (u, v)^e` then `u² + Nv² = c`; when `c` is not a value of
the form, `(a, b)` is not a power. Half-integer pairs `(u/2, v/2)` are covered by testing
`2^e · (a, b)`.
-/

namespace Fermat.Reconstruction

/-- The cube of the pair `(u, v)` for the form `a² + N b²`, and its value. -/
theorem norm_cube (N u v : ℤ) :
    (u ^ 3 - 3 * N * u * v ^ 2) ^ 2 + N * (3 * u ^ 2 * v - N * v ^ 3) ^ 2 =
      (u ^ 2 + N * v ^ 2) ^ 3 := by ring

/-- The fifth power of the pair `(u, v)` for the form `a² + N b²`, and its value. -/
theorem norm_fifth (N u v : ℤ) :
    (u ^ 5 - 10 * N * u ^ 3 * v ^ 2 + 5 * N ^ 2 * u * v ^ 4) ^ 2 +
        N * (5 * u ^ 4 * v - 10 * N * u ^ 2 * v ^ 3 + N ^ 2 * v ^ 5) ^ 2 =
      (u ^ 2 + N * v ^ 2) ^ 5 := by ring

theorem not_rep_26_3 (u v : ℤ) : u ^ 2 + 26 * v ^ 2 ≠ 3 := by
  intro h
  have hv1 : v ≤ 0 := by nlinarith [sq_nonneg u]
  have hv2 : 0 ≤ v := by nlinarith [sq_nonneg u]
  have hu1 : u ≤ 1 := by nlinarith [sq_nonneg v]
  have hu2 : -1 ≤ u := by nlinarith [sq_nonneg v]
  interval_cases u <;> interval_cases v <;> norm_num at h

theorem not_rep_23_12 (u v : ℤ) : u ^ 2 + 23 * v ^ 2 ≠ 12 := by
  intro h
  have hv1 : v ≤ 0 := by nlinarith [sq_nonneg u]
  have hv2 : 0 ≤ v := by nlinarith [sq_nonneg u]
  have hu1 : u ≤ 3 := by nlinarith [sq_nonneg v]
  have hu2 : -3 ≤ u := by nlinarith [sq_nonneg v]
  interval_cases u <;> interval_cases v <;> norm_num at h

theorem not_rep_47_12 (u v : ℤ) : u ^ 2 + 47 * v ^ 2 ≠ 12 := by
  intro h
  have hv1 : v ≤ 0 := by nlinarith [sq_nonneg u]
  have hv2 : 0 ≤ v := by nlinarith [sq_nonneg u]
  have hu1 : u ≤ 3 := by nlinarith [sq_nonneg v]
  have hu2 : -3 ≤ u := by nlinarith [sq_nonneg v]
  interval_cases u <;> interval_cases v <;> norm_num at h

theorem not_rep_5 (u v : ℤ) : u ^ 2 + 5 * v ^ 2 ≠ 3 ∧ u ^ 2 + 5 * v ^ 2 ≠ 7 := by
  constructor <;>
  · intro h
    have hv1 : v ≤ 1 := by nlinarith [sq_nonneg u]
    have hv2 : -1 ≤ v := by nlinarith [sq_nonneg u]
    have hu1 : u ≤ 2 := by nlinarith [sq_nonneg v]
    have hu2 : -2 ≤ u := by nlinarith [sq_nonneg v]
    interval_cases u <;> interval_cases v <;> norm_num at h

/-- **The cube lemma is false for `a² + 26b²`.** `1² + 26·1² = 3³` with `1, 1` coprime, but
`(1, 1)` is not, even up to signs, the cube of a pair of integers. (Equality up to sign is
written as equality of squares.) -/
theorem cube_lemma_fails_26 :
    (1 : ℤ) ^ 2 + 26 * 1 ^ 2 = 3 ^ 3 ∧
      ∀ u v : ℤ, (u ^ 3 - 3 * 26 * u * v ^ 2) ^ 2 = 1 ^ 2 →
        (3 * u ^ 2 * v - 26 * v ^ 3) ^ 2 = 1 ^ 2 → False := by
  refine ⟨by norm_num, fun u v h1 h2 => ?_⟩
  have h := norm_cube 26 u v
  rw [h1, h2] at h
  have h' : (u ^ 2 + 26 * v ^ 2) ^ 3 = 3 ^ 3 := by rw [← h]; norm_num
  exact not_rep_26_3 u v ((Odd.strictMono_pow (by decide : Odd 3)).injective h')

/-- **The cube lemma is false for `a² + 23b²`, even allowing halves.** `2² + 23·1² = 3³`, but
`(2, 1)` is not the cube of any pair `(u/2, v/2)`: that would make `(u, v)³ = ±8·(2, 1)`.
So pairs for this form do not factor uniquely. (`Y² + 23Z²` is the form attached to exponent 23;
what exponent 23 needs is the 23rd-power lemma, which survives because the defect has order 3.) -/
theorem cube_lemma_fails_23 :
    (2 : ℤ) ^ 2 + 23 * 1 ^ 2 = 3 ^ 3 ∧
      ∀ u v : ℤ, (u ^ 3 - 3 * 23 * u * v ^ 2) ^ 2 = 16 ^ 2 →
        (3 * u ^ 2 * v - 23 * v ^ 3) ^ 2 = 8 ^ 2 → False := by
  refine ⟨by norm_num, fun u v h1 h2 => ?_⟩
  have h := norm_cube 23 u v
  rw [h1, h2] at h
  have h' : (u ^ 2 + 23 * v ^ 2) ^ 3 = 12 ^ 3 := by rw [← h]; norm_num
  exact not_rep_23_12 u v ((Odd.strictMono_pow (by decide : Odd 3)).injective h')

/-- **The fifth-power lemma is false for `a² + 47b²`, even allowing halves.**
`14² + 47·1² = 3⁵`, but `(14, 1)` is not the fifth power of any pair `(u/2, v/2)`. -/
theorem fifth_lemma_fails_47 :
    (14 : ℤ) ^ 2 + 47 * 1 ^ 2 = 3 ^ 5 ∧
      ∀ u v : ℤ, (u ^ 5 - 10 * 47 * u ^ 3 * v ^ 2 + 5 * 47 ^ 2 * u * v ^ 4) ^ 2 = 448 ^ 2 →
        (5 * u ^ 4 * v - 10 * 47 * u ^ 2 * v ^ 3 + 47 ^ 2 * v ^ 5) ^ 2 = 32 ^ 2 → False := by
  refine ⟨by norm_num, fun u v h1 h2 => ?_⟩
  have h := norm_fifth 47 u v
  rw [h1, h2] at h
  have h' : (u ^ 2 + 47 * v ^ 2) ^ 5 = 12 ^ 5 := by rw [← h]; norm_num
  exact not_rep_47_12 u v ((Odd.strictMono_pow (by decide : Odd 5)).injective h')

/-- The anomaly Fermat himself ran into: `21 = 1² + 5·2²` is a value of `a² + 5b²` with coprime
arguments, yet neither of its prime factors `3`, `7` is. For `a² + b²`, `a² + 2b²`, `a² + 3b²`
this never happens. -/
theorem five_anomaly :
    (21 : ℤ) = 1 ^ 2 + 5 * 2 ^ 2 ∧ (21 : ℤ) = 3 * 7 ∧
      ∀ u v : ℤ, u ^ 2 + 5 * v ^ 2 ≠ 3 ∧ u ^ 2 + 5 * v ^ 2 ≠ 7 :=
  ⟨by norm_num, by norm_num, not_rep_5⟩

end Fermat.Reconstruction
