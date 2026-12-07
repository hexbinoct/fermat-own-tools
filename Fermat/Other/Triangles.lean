import Mathlib.Data.Int.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Right triangles in whole numbers: `m² − n²`, `2mn`, `m² + n²`

The classification of right triangles whose sides have no common factor, proved inside the
integers. Classical: it is the rule of Euclid (*Elements* X, Lemma 1 before Proposition 29;
recalled, not checked here against the text), and Fermat used it freely.

> **`right_triangle_classification`.** If `x² + y² = z²`, `x` and `y` have no common factor,
> `x` is odd and `z > 0`, then there are `m ≥ 0` and `n`, without common factor and of opposite
> parity, with `x = m² − n²`, `y = 2mn`, `z = m² + n²`.

## The proof

`y` is even, since the sum of two odd squares leaves remainder 2 on division by 4 and a square
never does. So `z` is odd, and `z − x = 2u`, `z + x = 2v`, `y = 2w` with `u·v = w²`. A common
factor of `u` and `v` divides `v − u = x` and `u·v = w²`, hence `x` and `y`; so there is none. Two
numbers without common factor whose product is a square are squares up to sign
(`Int.sq_of_isCoprime`), and here `u + v = z > 0` and `u·v ≥ 0` make both non-negative:
`v = m²`, `u = n²`. Then `w = ±mn`, and the sign goes into `n`.

## Relation to Mathlib

Mathlib has this statement as `PythagoreanTriple.coprime_classification'`
(`Mathlib/NumberTheory/PythagoreanTriples.lean`). Its proof divides by `z` and parametrises the
points of the circle with rational coordinates, so every theorem that uses it formally depends
on several hundred facts about rational numbers. The proof here does not leave `ℤ`, and this
file does not import Mathlib's. From Mathlib it takes `Int.sq_of_isCoprime` (unique
factorisation in `ℤ`).
-/

namespace Fermat.Other

/-- If `m² − n²` is odd, then one of `m`, `n` is even and the other odd. -/
theorem opposite_parity_of_sq_sub_sq_odd {m n : ℤ} (h : (m ^ 2 - n ^ 2) % 2 = 1) :
    m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0 := by
  rw [Int.sub_emod, pow_two, pow_two, Int.mul_emod m, Int.mul_emod n] at h
  rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
    rcases Int.emod_two_eq_zero_or_one n with hn | hn
  · rw [hm, hn] at h
    exact absurd h (by decide)
  · exact Or.inl ⟨hm, hn⟩
  · exact Or.inr ⟨hm, hn⟩
  · rw [hm, hn] at h
    exact absurd h (by decide)

/-- In a right triangle with one side odd, the hypotenuse is odd and the other side even: the
sum of two odd squares is not a square. -/
theorem even_odd_of_right_triangle {x y z : ℤ} (h : x ^ 2 + y ^ 2 = z ^ 2) (hx : x % 2 = 1) :
    y % 2 = 0 ∧ z % 2 = 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, x = 2 * a + 1 := ⟨x / 2, by omega⟩
  rcases Int.emod_two_eq_zero_or_one y with hy | hy <;>
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
  · -- `y`, `z` even: an odd number equal to an even one
    exfalso
    obtain ⟨b, rfl⟩ : ∃ b : ℤ, y = 2 * b := ⟨y / 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c : ℤ, z = 2 * c := ⟨z / 2, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * k = 1 :=
      ⟨2 * c ^ 2 - 2 * a ^ 2 - 2 * a - 2 * b ^ 2, by linear_combination (-1 : ℤ) * h⟩
    omega
  · exact ⟨hy, hz⟩
  · -- `y` odd, `z` even: remainder 2 against remainder 0 on division by 4
    exfalso
    obtain ⟨b, rfl⟩ : ∃ b : ℤ, y = 2 * b + 1 := ⟨y / 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c : ℤ, z = 2 * c := ⟨z / 2, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, 4 * k = 2 :=
      ⟨c ^ 2 - a ^ 2 - a - b ^ 2 - b, by linear_combination (-1 : ℤ) * h⟩
    omega
  · -- `y`, `z` odd: an even number equal to an odd one
    exfalso
    obtain ⟨b, rfl⟩ : ∃ b : ℤ, y = 2 * b + 1 := ⟨y / 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c : ℤ, z = 2 * c + 1 := ⟨z / 2, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * k = 1 :=
      ⟨2 * c ^ 2 + 2 * c - 2 * a ^ 2 - 2 * a - 2 * b ^ 2 - 2 * b,
        by linear_combination (-1 : ℤ) * h⟩
    omega

/-- A number that is not negative and is a square up to sign is a square. -/
theorem sq_of_nonneg_of_sq_or_neg_sq {u : ℤ} (hu : 0 ≤ u) (h : ∃ a : ℤ, u = a ^ 2 ∨ u = -a ^ 2) :
    ∃ a : ℤ, u = a ^ 2 := by
  obtain ⟨a, ha | ha⟩ := h
  · exact ⟨a, ha⟩
  · refine ⟨0, ?_⟩
    have := sq_nonneg a
    rw [zero_pow two_ne_zero]
    omega

/-- **Right triangles without common factor.** If `x² + y² = z²` with `x`, `y` without common
factor, `x` odd and `z > 0`, then `x = m² − n²`, `y = 2mn`, `z = m² + n²` for some `m ≥ 0` and
`n` without common factor, one even and one odd.

The statement is that of Mathlib's `PythagoreanTriple.coprime_classification'`; the proof stays
inside the integers. -/
theorem right_triangle_classification {x y z : ℤ} (h : x ^ 2 + y ^ 2 = z ^ 2)
    (hc : Int.gcd x y = 1) (hx : x % 2 = 1) (hz : 0 < z) :
    ∃ m n : ℤ, x = m ^ 2 - n ^ 2 ∧ y = 2 * m * n ∧ z = m ^ 2 + n ^ 2 ∧ Int.gcd m n = 1 ∧
      (m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) ∧ 0 ≤ m := by
  obtain ⟨hy2, hz2⟩ := even_odd_of_right_triangle h hx
  -- `y = 2w`, `z − x = 2u`, `z + x = 2v`
  obtain ⟨w, rfl⟩ : ∃ w : ℤ, y = 2 * w := ⟨y / 2, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, z - x = 2 * u := ⟨(z - x) / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, z + x = 2 * v := ⟨(z + x) / 2, by omega⟩
  obtain rfl : x = v - u := by omega
  obtain rfl : z = v + u := by omega
  have huvw : u * v = w ^ 2 := by
    have h4 : 4 * (u * v) = 4 * w ^ 2 := by linear_combination (-1 : ℤ) * h
    omega
  -- `u` and `v` have no common factor
  have hxw : IsCoprime (v - u) (w ^ 2) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hc).of_mul_right_right.pow_right
  rw [← huvw] at hxw
  have huv : IsCoprime u v := by
    obtain ⟨a, b, hab⟩ := hxw.of_mul_right_left
    exact ⟨b - a, a, by linear_combination hab⟩
  -- both are non-negative
  have hw0 : 0 ≤ u * v := huvw ▸ sq_nonneg w
  have hu0 : 0 ≤ u := by
    by_contra hneg
    have hv0 : 0 < v := by omega
    have : u * v < 0 := mul_neg_of_neg_of_pos (by omega) hv0
    omega
  have hv0 : 0 ≤ v := by
    by_contra hneg
    have hu1 : 0 < u := by omega
    have : u * v < 0 := mul_neg_of_pos_of_neg hu1 (by omega)
    omega
  -- so both are squares
  obtain ⟨n, rfl⟩ := sq_of_nonneg_of_sq_or_neg_sq hu0 (Int.sq_of_isCoprime huv huvw)
  obtain ⟨m, rfl⟩ := sq_of_nonneg_of_sq_or_neg_sq hv0
    (Int.sq_of_isCoprime huv.symm (by rw [mul_comm]; exact huvw))
  have hmn : IsCoprime m n := (IsCoprime.pow_iff two_pos two_pos).mp huv.symm
  have hw : w ^ 2 = (m * n) ^ 2 := by rw [← huvw]; ring
  -- `m ≥ 0` after a change of sign of both; `w = m n` after a change of sign of `n`
  rcases le_total 0 m with hm0 | hm0
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with rfl | rfl
    · exact ⟨m, n, rfl, by ring, rfl, Int.isCoprime_iff_gcd_eq_one.mp hmn,
        opposite_parity_of_sq_sub_sq_odd hx, hm0⟩
    · refine ⟨m, -n, by ring, by ring, by ring, Int.isCoprime_iff_gcd_eq_one.mp hmn.neg_right,
        ?_, hm0⟩
      rcases opposite_parity_of_sq_sub_sq_odd hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨h1, by omega⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with rfl | rfl
    · refine ⟨-m, -n, by ring, by ring, by ring,
        Int.isCoprime_iff_gcd_eq_one.mp hmn.neg_neg, ?_, by omega⟩
      rcases opposite_parity_of_sq_sub_sq_odd hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · refine ⟨-m, n, by ring, by ring, by ring,
        Int.isCoprime_iff_gcd_eq_one.mp hmn.neg_left, ?_, by omega⟩
      rcases opposite_parity_of_sq_sub_sq_odd hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr ⟨by omega, h2⟩

end Fermat.Other
