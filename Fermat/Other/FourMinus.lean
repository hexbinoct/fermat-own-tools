import Fermat.Other.Triangles
import Mathlib.Data.Int.Lemmas
import Mathlib.NumberTheory.FLT.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The area of a right triangle is never a square: `x⁴ − y⁴ = z²`

This is the one theorem for which Fermat's own proof survives (his Observation 45 on Diophantus;
recalled, not checked here against the primary text): *the area of a right triangle whose sides
are whole numbers is never a square number.* In symbols: if `a² + b² = c²` then `a·b/2` is not a
square. He proved it by infinite descent, and the proof passes through the statement that the
difference of two fourth powers is never a square, `x⁴ − y⁴ = z²`.

All results in this file are classical. What is done here is a formal proof with nothing beyond
what Fermat had: the parametrisation of right triangles (`m² − n²`, `2mn`, `m² + n²`), the fact
that two numbers with no common factor whose product is a square are both squares, and descent.

## The descent

Suppose `x⁴ − y⁴ = z²` with `y`, `z` non-zero and `x`, `y` without common factor. Then
`z² + (y²)² = (x²)²` is a right triangle with no common factor, so its sides are
`m² − n²`, `2mn`, `m² + n²` with `x² = m² + n²`.

* **`y` odd.** Then `y² = m² − n²`, and multiplying, `m⁴ − n⁴ = (x y)²`: the same equation
  again, with `m² < m² + n² = x²`.
* **`y` even.** Then `y² = 2mn`. One of `m`, `n` is even, they have no common factor, so one is
  twice a square and the other a square: `{m, n} = {2a², b²}`, and `x² = b⁴ + 4a⁴`. This is a
  second right triangle, `(b²)² + (2a²)² = x²`, with sides `p² − q²`, `2pq`, `p² + q²`. From
  `a² = pq` both `p = r²` and `q = s²` are squares, so `b² = r⁴ − s⁴`: the same equation again,
  with `r² = p < p² + q² = |x|`.

In both cases a solution yields one with a smaller `|x|`, which cannot go on for ever
(`fourMinus_descent`, `not_fourMinus_coprime`). Removing a common factor gives the general
statement (`not_fourMinus`).

The second half of the even case is by itself a descent step from `b⁴ + 4a⁴ = c²` to
`r⁴ − s⁴ = b²` (`fourPlusFour_descent`), which is why `x⁴ + 4y⁴ = z²` is settled at the same time.

## Results

* `not_fourMinus`: `x⁴ − y⁴ = z²` has no solution in integers with `y ≠ 0`, `z ≠ 0`.
* `not_fourPlusFour`: `x⁴ + 4y⁴ = z²` has no solution in integers with `x ≠ 0`, `y ≠ 0`.
* `fermat_right_triangle`: for positive integers with `a² + b² = c²`, `a·b ≠ 2d²`
  (the area `ab/2` is not a square). `area_ne_sq` is the same for all integers with `d ≠ 0`,
  `rat_area_ne_sq` for rational sides and a rational square.
* `one_not_congruent`: no right triangle with rational sides has area 1.
* `not_fourMinus_four`, `fermatLastTheoremFor_four`: `x⁴ − y⁴ = z⁴` is impossible in non-zero
  integers, that is, Fermat's Last Theorem for exponent 4.

## Relation to Mathlib

Mathlib has `not_fermat_42` (`a⁴ + b⁴ ≠ c²`) in `Mathlib/NumberTheory/FLT/Four.lean`, and deduces
exponent 4 from it. The equation `x⁴ − y⁴ = z²` is a different one and is not in Mathlib. The
descent here is self-contained: it does not use `not_fermat_42`, and this file does not import
`Mathlib/NumberTheory/FLT/Four.lean`. The classification of right triangles without common
factor is the project's own, proved inside the integers (`right_triangle_classification` in
`Fermat/Other/Triangles.lean`); Mathlib's `PythagoreanTriple.coprime_classification'` is not
used, because its proof parametrises the circle over the rationals. From Mathlib the descent
takes `Int.sq_of_isCoprime` (unique factorisation in `ℤ`) and nothing else of substance.
So `fermatLastTheoremFor_four` is a second proof of exponent 4, independent of Mathlib's.
-/

namespace Fermat.Other

/-! ### Small tools -/

/-- `√2` is irrational, in whole numbers: `n² = 2m²` forces `m = 0`. By descent. -/
theorem sq_eq_two_mul_sq {n m : ℤ} (h : n ^ 2 = 2 * m ^ 2) : m = 0 := by
  induction hk : m.natAbs using Nat.strong_induction_on generalizing n m with
  | _ k ih =>
    by_contra hm
    obtain ⟨n1, rfl⟩ : (2 : ℤ) ∣ n := Int.prime_two.dvd_of_dvd_pow ⟨m ^ 2, h⟩
    obtain ⟨m1, rfl⟩ : (2 : ℤ) ∣ m :=
      Int.prime_two.dvd_of_dvd_pow (show (2 : ℤ) ∣ m ^ 2 from ⟨n1 ^ 2, by linarith⟩)
    have h1 : n1 ^ 2 = 2 * m1 ^ 2 := by linarith
    have hm1 : m1 ≠ 0 := by
      rintro rfl
      exact hm (by simp)
    have hlt : m1.natAbs < k := by
      have := Int.natAbs_pos.mpr hm1
      rw [← hk, Int.natAbs_mul]
      norm_num
      omega
    exact hm1 (ih _ hlt h1 rfl)

theorem not_isUnit_two : ¬ IsUnit (2 : ℤ) := by
  rw [Int.isUnit_iff]; omega

/-- Two numbers without common factor, one of them not negative, whose product is a non-zero
square: both are non-zero squares. -/
theorem sq_sq_of_coprime_mul {u v w : ℤ} (huv : IsCoprime u v) (hpos : 0 ≤ u ∨ 0 ≤ v)
    (hw : w ≠ 0) (h : u * v = w ^ 2) :
    ∃ a b : ℤ, u = a ^ 2 ∧ v = b ^ 2 ∧ a ≠ 0 ∧ b ≠ 0 := by
  have hw2 : 0 < w ^ 2 := by positivity
  have huv0 : 0 < u * v := h ▸ hw2
  obtain ⟨hu, hv⟩ : 0 < u ∧ 0 < v := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos huv0 with h1 | ⟨h1, h2⟩
    · exact h1
    · rcases hpos with h3 | h3 <;> linarith
  obtain ⟨a, ha | ha⟩ := Int.sq_of_isCoprime huv h
  swap
  · linarith [sq_nonneg a]
  obtain ⟨b, hb | hb⟩ := Int.sq_of_isCoprime huv.symm (by rw [mul_comm]; exact h)
  swap
  · linarith [sq_nonneg b]
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · intro h0
    rw [h0] at ha
    norm_num at ha
    exact hu.ne' ha
  · intro h0
    rw [h0] at hb
    norm_num at hb
    exact hv.ne' hb

theorem odd_of_sq_odd {b : ℤ} (h : b ^ 2 % 2 = 1) : b % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · have : (2 : ℤ) ∣ b ^ 2 := dvd_pow (Int.dvd_of_emod_eq_zero hb) two_ne_zero
    omega
  · exact hb

theorem sq_odd_of_odd {b : ℤ} (h : b % 2 = 1) : b ^ 2 % 2 = 1 :=
  Int.odd_iff.mp (Int.odd_iff.mpr h).pow

/-! ### The two descent steps -/

/-- From `b⁴ + 4a⁴ = c²` to `r⁴ − s⁴ = t²`, with `r² < c`. -/
theorem fourPlusFour_descent {a b c : ℤ} (hab : IsCoprime a b) (hb : b % 2 = 1) (ha : a ≠ 0)
    (hc : 0 < c) (h : b ^ 4 + 4 * a ^ 4 = c ^ 2) :
    ∃ r s t : ℤ, IsCoprime r s ∧ s ≠ 0 ∧ t ≠ 0 ∧ r ^ 4 - s ^ 4 = t ^ 2 ∧ r ^ 2 < c := by
  have hpt : (b ^ 2) ^ 2 + (2 * a ^ 2) ^ 2 = c ^ 2 := by
    linear_combination h
  have hb2 : IsCoprime b 2 := by
    obtain ⟨k, hk⟩ := Int.odd_iff.mpr hb
    exact ⟨1, -k, by rw [hk]; ring⟩
  have hgcd : Int.gcd (b ^ 2) (2 * a ^ 2) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (hb2.mul_right hab.symm.pow_right).pow_left
  obtain ⟨p, q, hbpq, hapq, hcpq, hpq, -, hp0⟩ :=
    right_triangle_classification hpt hgcd (sq_odd_of_odd hb) hc
  have hpq' : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr hpq
  obtain ⟨r, s, rfl, rfl, hr, hs⟩ :=
    sq_sq_of_coprime_mul hpq' (Or.inl hp0) ha (by linarith : p * q = a ^ 2)
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  refine ⟨r, s, b, (IsCoprime.pow_iff two_pos two_pos).mp hpq', hs, hb0, by rw [hbpq]; ring, ?_⟩
  have hr2 : 1 ≤ r ^ 2 := by
    have : 0 < r ^ 2 := by positivity
    omega
  have hs2 : 0 < s ^ 2 := by positivity
  rw [hcpq]
  nlinarith

/-- The even case of the main descent, after `y² = 2mn` has been split: `u·v` is a square,
`v` is odd and `x² = 4u² + v²`. -/
theorem fourMinus_descent_even {x u v w : ℤ} (huv : IsCoprime u v) (hpos : 0 ≤ u ∨ 0 ≤ v)
    (hv : v % 2 = 1) (hw : w ≠ 0) (huvw : u * v = w ^ 2) (hx : x ^ 2 = 4 * u ^ 2 + v ^ 2) :
    ∃ r s t : ℤ, IsCoprime r s ∧ s ≠ 0 ∧ t ≠ 0 ∧ r ^ 4 - s ^ 4 = t ^ 2 ∧ r ^ 2 < x ^ 2 := by
  obtain ⟨a, b, rfl, rfl, ha, hb⟩ := sq_sq_of_coprime_mul huv hpos hw huvw
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : 0 < b ^ 2 := by positivity
    nlinarith [sq_nonneg (a ^ 2)]
  have habs : 0 < |x| := abs_pos.mpr hx0
  obtain ⟨r, s, t, hrs, hs, ht, hrst, hlt⟩ :=
    fourPlusFour_descent (c := |x|) ((IsCoprime.pow_iff two_pos two_pos).mp huv)
      (odd_of_sq_odd hv) ha habs (by rw [sq_abs, hx]; ring)
  refine ⟨r, s, t, hrs, hs, ht, hrst, ?_⟩
  have : |x| ≤ |x| ^ 2 := by nlinarith
  rw [sq_abs] at this
  linarith

/-- **The descent.** A solution of `x⁴ − y⁴ = z²` without common factor and with `y z ≠ 0`
gives another one with smaller `x²`. -/
theorem fourMinus_descent {x y z : ℤ} (hxy : IsCoprime x y) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ r s t : ℤ, IsCoprime r s ∧ s ≠ 0 ∧ t ≠ 0 ∧ r ^ 4 - s ^ 4 = t ^ 2 ∧ r ^ 2 < x ^ 2 := by
  have hx : x ≠ 0 := by
    rintro rfl
    have h1 : 0 < y ^ 4 := by positivity
    have h2 : 0 < z ^ 2 := by positivity
    linarith
  have hzy : IsCoprime z y := by
    have h1 : IsCoprime (x ^ 4 + y ^ 4 * (-1)) (y ^ 4) := (hxy.pow).add_mul_left_left (-1)
    have h2 : IsCoprime (z ^ 2) (y ^ 4) := by
      rw [← h]
      convert h1 using 1
      ring
    exact (IsCoprime.pow_iff two_pos four_pos).mp h2
  have hx2 : 0 < x ^ 2 := by positivity
  rcases Int.emod_two_eq_zero_or_one y with hy2 | hy2
  · -- `y` even, so `z` odd: the triangle is `(z, y², x²)`
    have hz2 : z % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one z with hz2 | hz2
      · exact absurd (hzy.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hz2)
          (Int.dvd_of_emod_eq_zero hy2)) not_isUnit_two
      · exact hz2
    have hpt : z ^ 2 + (y ^ 2) ^ 2 = (x ^ 2) ^ 2 := by
      linear_combination (-1 : ℤ) * h
    have hgcd : Int.gcd z (y ^ 2) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hzy.pow_right
    obtain ⟨m, n, -, hymn, hxmn, hmn, hpar, hm0⟩ :=
      right_triangle_classification hpt hgcd hz2 hx2
    have hmn' : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
    obtain ⟨y1, rfl⟩ : (2 : ℤ) ∣ y := Int.dvd_of_emod_eq_zero hy2
    have hy1 : y1 ≠ 0 := by
      rintro rfl
      exact hy (by simp)
    rcases hpar with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩
    · -- `m = 2 m1` even, `n` odd
      obtain ⟨m1, rfl⟩ : (2 : ℤ) ∣ m := Int.dvd_of_emod_eq_zero hm2
      exact fourMinus_descent_even (u := m1) (v := n) (w := y1) hmn'.of_mul_left_right
        (Or.inl (by omega)) hn2 hy1 (by linarith) (by rw [hxmn]; ring)
    · -- `m` odd, `n = 2 n1` even
      obtain ⟨n1, rfl⟩ : (2 : ℤ) ∣ n := Int.dvd_of_emod_eq_zero hn2
      exact fourMinus_descent_even (u := n1) (v := m) (w := y1) hmn'.of_mul_right_right.symm
        (Or.inr hm0) hm2 hy1 (by linarith) (by rw [hxmn]; ring)
  · -- `y` odd: the triangle is `(y², z, x²)`
    have hpt : (y ^ 2) ^ 2 + z ^ 2 = (x ^ 2) ^ 2 := by
      linear_combination (-1 : ℤ) * h
    have hgcd : Int.gcd (y ^ 2) z = 1 := Int.isCoprime_iff_gcd_eq_one.mp hzy.symm.pow_left
    obtain ⟨m, n, hymn, hzmn, hxmn, hmn, -, -⟩ :=
      right_triangle_classification hpt hgcd (sq_odd_of_odd hy2) hx2
    have hn : n ≠ 0 := by
      rintro rfl
      exact hz (by rw [hzmn]; ring)
    refine ⟨m, n, x * y, Int.isCoprime_iff_gcd_eq_one.mpr hmn, hn, mul_ne_zero hx hy, ?_, ?_⟩
    · rw [mul_pow, hymn, hxmn]
      ring
    · have : 0 < n ^ 2 := by positivity
      rw [hxmn]
      linarith

/-! ### The theorem -/

/-- `x⁴ − y⁴ = z²` has no solution with `x`, `y` without common factor and `y z ≠ 0`. -/
theorem not_fourMinus_coprime {x y z : ℤ} (hxy : IsCoprime x y) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  induction hN : x.natAbs using Nat.strong_induction_on generalizing x y z with
  | _ N ih =>
    intro h
    obtain ⟨r, s, t, hrs, hs, ht, hrst, hlt⟩ := fourMinus_descent hxy hy hz h
    exact ih r.natAbs (by rw [← hN]; exact Int.natAbs_lt_iff_sq_lt.mpr hlt) hrs hs ht rfl hrst

/-- **The difference of two fourth powers is never a square**: `x⁴ − y⁴ = z²` has no solution
in integers with `y ≠ 0` and `z ≠ 0`. -/
theorem not_fourMinus {x y z : ℤ} (hy : y ≠ 0) (hz : z ≠ 0) : x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro h
  have hg : 0 < Int.gcd x y := Int.gcd_pos_of_ne_zero_right _ hy
  obtain ⟨x1, y1, hg1, hx1, hy1⟩ := Int.exists_gcd_one hg
  have hd : ((Int.gcd x y : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  generalize ((Int.gcd x y : ℕ) : ℤ) = d at hx1 hy1 hd
  subst hx1 hy1
  have hdz : d ^ 2 ∣ z :=
    (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨x1 ^ 4 - y1 ^ 4, by rw [← h]; ring⟩
  obtain ⟨z1, rfl⟩ := hdz
  have hd4 : d ^ 4 ≠ 0 := pow_ne_zero 4 hd
  have h1 : x1 ^ 4 - y1 ^ 4 = z1 ^ 2 := by
    apply mul_left_cancel₀ hd4
    linear_combination h
  have hy1 : y1 ≠ 0 := by
    rintro rfl
    exact hy (by simp)
  have hz1 : z1 ≠ 0 := by
    rintro rfl
    exact hz (by simp)
  exact not_fourMinus_coprime (Int.isCoprime_iff_gcd_eq_one.mpr hg1) hy1 hz1 h1

/-- The same, read the other way: a solution of `x⁴ − y⁴ = z²` has `y = 0` or `z = 0`. -/
theorem eq_zero_of_fourMinus {x y z : ℤ} (h : x ^ 4 - y ^ 4 = z ^ 2) : y = 0 ∨ z = 0 := by
  by_contra hne
  rw [not_or] at hne
  exact not_fourMinus hne.1 hne.2 h

/-! ### `x⁴ + 4y⁴ = z²` -/

/-- `x⁴ + 4y⁴ = z²` has no solution in integers with `x ≠ 0` and `y ≠ 0`. If it had one, then
`z⁴ − (2xy)⁴ = (x⁴ − 4y⁴)²`. -/
theorem not_fourPlusFour {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) : x ^ 4 + 4 * y ^ 4 ≠ z ^ 2 := by
  intro h
  have key : z ^ 4 - (2 * x * y) ^ 4 = (x ^ 4 - 4 * y ^ 4) ^ 2 := by
    linear_combination (-(x ^ 4 + 4 * y ^ 4 + z ^ 2)) * h
  refine not_fourMinus (mul_ne_zero (mul_ne_zero two_ne_zero hx) hy) ?_ key
  intro h0
  have h1 : (x ^ 2) ^ 2 = (2 * y ^ 2) ^ 2 := by linear_combination h0
  exact hy (sq_eq_two_mul_sq ((sq_eq_sq₀ (by positivity) (by positivity)).mp h1))

/-! ### Fermat's statement: the area of a right triangle is not a square -/

/-- If `a² + b² = c²` in integers and `d ≠ 0`, then `a·b ≠ 2d²`. If it were, then
`c⁴ − (2d)⁴ = (a² − b²)²`. -/
theorem area_ne_sq {a b c d : ℤ} (h : a ^ 2 + b ^ 2 = c ^ 2) (hd : d ≠ 0) :
    a * b ≠ 2 * d ^ 2 := by
  intro hab
  have key : c ^ 4 - (2 * d) ^ 4 = (a ^ 2 - b ^ 2) ^ 2 := by
    linear_combination (-(a ^ 2 + b ^ 2 + c ^ 2)) * h + 4 * (a * b + 2 * d ^ 2) * hab
  refine not_fourMinus (mul_ne_zero two_ne_zero hd) ?_ key
  intro h0
  have h1 : (a ^ 2) ^ 2 = (2 * d ^ 2) ^ 2 := by
    linear_combination a ^ 2 * h0 + (a * b + 2 * d ^ 2) * hab
  exact hd (sq_eq_two_mul_sq ((sq_eq_sq₀ (by positivity) (by positivity)).mp h1))

/-- **Fermat's right triangle theorem** (Observation 45 on Diophantus): the area `a·b/2` of a
right triangle with whole-number sides `a`, `b`, `c` is never a square `d²`. -/
theorem fermat_right_triangle {a b c d : ℤ} (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c)
    (hd : 0 < d) (h : a ^ 2 + b ^ 2 = c ^ 2) : a * b ≠ 2 * d ^ 2 :=
  area_ne_sq h hd.ne'

/-- Fermat's right triangle theorem for natural numbers. -/
theorem fermat_right_triangle_nat {a b c d : ℕ} (hd : d ≠ 0) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    a * b ≠ 2 * d ^ 2 := by
  intro hab
  exact area_ne_sq (a := a) (b := b) (c := c) (d := d) (by exact_mod_cast h)
    (by exact_mod_cast hd) (by exact_mod_cast hab)

/-- The area of a right triangle with rational sides is not the square of a non-zero rational
number. (Sides are not required to be positive.) -/
theorem rat_area_ne_sq {a b c d : ℚ} (h : a ^ 2 + b ^ 2 = c ^ 2) (hd : d ≠ 0) :
    a * b / 2 ≠ d ^ 2 := by
  intro hab
  have ha' := Rat.mul_den_eq_num a
  have hb' := Rat.mul_den_eq_num b
  have hc' := Rat.mul_den_eq_num c
  have hd' := Rat.mul_den_eq_num d
  -- multiply everything by the product `N` of the four denominators
  have hA : ((a.num * (b.den * c.den * d.den) : ℤ) : ℚ)
      = a * (a.den * b.den * c.den * d.den) := by
    push_cast
    linear_combination (-(b.den * c.den * d.den : ℚ)) * ha'
  have hB : ((b.num * (a.den * c.den * d.den) : ℤ) : ℚ)
      = b * (a.den * b.den * c.den * d.den) := by
    push_cast
    linear_combination (-(a.den * c.den * d.den : ℚ)) * hb'
  have hC : ((c.num * (a.den * b.den * d.den) : ℤ) : ℚ)
      = c * (a.den * b.den * c.den * d.den) := by
    push_cast
    linear_combination (-(a.den * b.den * d.den : ℚ)) * hc'
  have hD : ((d.num * (a.den * b.den * c.den) : ℤ) : ℚ)
      = d * (a.den * b.den * c.den * d.den) := by
    push_cast
    linear_combination (-(a.den * b.den * c.den : ℚ)) * hd'
  have hD0 : (d.num * (a.den * b.den * c.den) : ℤ) ≠ 0 := by
    have := Rat.num_ne_zero.mpr hd
    have := a.den_ne_zero
    have := b.den_ne_zero
    have := c.den_ne_zero
    positivity
  refine area_ne_sq (a := a.num * (b.den * c.den * d.den)) (b := b.num * (a.den * c.den * d.den))
    (c := c.num * (a.den * b.den * d.den)) (d := d.num * (a.den * b.den * c.den)) ?_ hD0 ?_
  · have : (((a.num * (b.den * c.den * d.den) : ℤ) : ℚ)) ^ 2
        + ((b.num * (a.den * c.den * d.den) : ℤ) : ℚ) ^ 2
        = ((c.num * (a.den * b.den * d.den) : ℤ) : ℚ) ^ 2 := by
      rw [hA, hB, hC]
      linear_combination (a.den * b.den * c.den * d.den : ℚ) ^ 2 * h
    exact_mod_cast this
  · have : ((a.num * (b.den * c.den * d.den) : ℤ) : ℚ)
        * ((b.num * (a.den * c.den * d.den) : ℤ) : ℚ)
        = 2 * ((d.num * (a.den * b.den * c.den) : ℤ) : ℚ) ^ 2 := by
      rw [hA, hB, hD]
      linear_combination 2 * (a.den * b.den * c.den * d.den : ℚ) ^ 2 * hab
    exact_mod_cast this

/-- **1 is not a congruent number**: no right triangle with rational sides has area 1. -/
theorem one_not_congruent : ¬ ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = 1 := by
  rintro ⟨a, b, c, h, hab⟩
  exact rat_area_ne_sq (d := 1) h one_ne_zero (by rw [hab]; norm_num)

/-! ### Exponent 4, independently of Mathlib's proof -/

/-- `x⁴ − y⁴ = z⁴` is impossible in integers with `y ≠ 0` and `z ≠ 0`. -/
theorem not_fourMinus_four {x y z : ℤ} (hy : y ≠ 0) (hz : z ≠ 0) : x ^ 4 - y ^ 4 ≠ z ^ 4 := by
  intro h
  exact not_fourMinus (z := z ^ 2) hy (pow_ne_zero 2 hz) (by rw [h]; ring)

/-- Fermat's Last Theorem for exponent 4, from `x⁴ − y⁴ = z²` instead of Mathlib's
`x⁴ + y⁴ = z²`. -/
theorem fermatLastTheoremFor_four : FermatLastTheoremFor 4 := by
  -- Natural numbers read as integers. (Mathlib's `fermatLastTheoremFor_iff_int` proves this
  -- direction by a detour through the rationals, so it is not used.)
  suffices hint : ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 4 + b ^ 4 ≠ c ^ 4 from
    fun a b c ha hb hc h => hint a b c (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hc) (by exact_mod_cast h)
  intro a b c ha hb _ h
  exact not_fourMinus_four (x := c) (y := b) (z := a) hb ha (by rw [← h]; ring)

end Fermat.Other
