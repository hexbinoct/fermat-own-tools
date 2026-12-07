import Fermat.GermainPlan.Basic

/-!
# A bound of order `p ^ 4` on restrictive primes, by counting points on lines

`Fermat/GermainPlan/Finite.lean` bounds the restrictive primes for an odd exponent `p` by
`schurBound p`, which grows like `p!`. This file proves a bound of order `p ^ 4`:

  a restrictive prime `q` for an odd exponent `p` is at most `p⁴ - 3p³ + 4p² - 2p + 4`.

The proof counts points and lines in the plane over the residues modulo `q`, and nothing else:
no sums of roots of unity, no real numbers.

1. **Two moments.** Let `P` be a set of points of the plane, not containing the origin. For a
   pair `v = (a, b)` let `inc P v` be the number of points of `P` on the line `a x + b y = 1`.
   A point other than the origin lies on exactly `q` of these lines, so
   `∑ inc P v = q · |P|`. Two points lie together on `q` lines if they are equal, on none if
   they are different but in line with the origin, and on at most one otherwise, so
   `∑ (inc P v) ^ 2 ≤ q · |P| + (number of ordered pairs not in line with the origin)`.
2. **A set that is closed under multiplication.** Let `H` be a set of `m` nonzero residues,
   closed under products and inverses, and `P = H × H`. Among the `m ^ 4` ordered pairs of
   points, at least `m ^ 3` are in line with the origin. Since there are `q ^ 2` pairs `v`,
   the two moments give `∑ (q · inc P v - m ^ 2) ^ 2 ≤ q ^ 2 · m ^ 2 · (q - m)`.
3. **Empty lines are expensive.** If `a x + b y = 1` has no solution with `a, b, x, y` in `H`,
   then each of the `m ^ 2` lines with `(a, b)` in `H × H` contributes `m ^ 4` to that sum.
   The `2m` lines `b y = 1` and `a x = 1` with `a`, `b` in `H` carry exactly `m` points each
   and contribute `m ^ 2 (q - m) ^ 2` each. Together: `m ^ 4 + 2 m (q - m) ^ 2 ≤ q ^ 2 (q - m)`.
4. **`p`-th powers.** Take for `H` the nonzero `p`-th powers modulo `q`. A residue has at most
   `p` `p`-th roots, so `p · m ≥ q - 1`. If `q` is restrictive and `p` is odd, the lines of
   step 3 are empty: `a x + b y = 1` would be `u ^ p + v ^ p + (-1) ^ p = 0`. The inequality
   of step 3 only gets harder to satisfy as `m` grows, so it holds with `(q - 1) / p` in place
   of `m`, and that forces `q ≤ p⁴ - 3p³ + 4p² - 2p + 4`. (This is the largest `q` that the
   inequality allows, for every odd `p` from 3 to 101: computed.)

A bound of this order is classical: Dickson (1909) and Hurwitz (1909) obtained it by counting
the solutions of the congruence, and counting points on lines in this way is standard in
finite geometry. It is derived again here from scratch. Dickson's own bound,
`(p - 1)² (p - 2)² + 6p - 2 = p⁴ - 6p³ + …`, is a little smaller; it is recalled, not proved
here.
-/

namespace Fermat

open Finset

namespace Lines

variable {q : ℕ} [Fact q.Prime]

/-! ## Points and lines -/

/-- The number of points of `P` on the line `a x + b y = 1`, where `v = (a, b)`. -/
def inc (P : Finset (ZMod q × ZMod q)) (v : ZMod q × ZMod q) : ℕ :=
  (P.filter fun z => v.1 * z.1 + v.2 * z.2 = 1).card

/-- A point other than the origin lies on exactly `q` lines `a x + b y = 1`. -/
theorem card_lines_through {z : ZMod q × ZMod q} (hz : z ≠ 0) :
    (univ.filter fun v : ZMod q × ZMod q => v.1 * z.1 + v.2 * z.2 = 1).card = q := by
  obtain ⟨x, y⟩ := z
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      rintro rfl
      exact hz (by rw [hx]; rfl)
    have e : (univ.filter fun v : ZMod q × ZMod q => v.1 * x + v.2 * y = 1) =
        univ.image fun a : ZMod q => (a, (1 - a * x) / y) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · intro h
        exact ⟨a, rfl, by rw [div_eq_iff hy]; linear_combination -h⟩
      · rintro ⟨a', rfl, rfl⟩
        rw [div_mul_cancel₀ _ hy]
        ring
    rw [e, card_image_of_injective _ fun a a' h => (Prod.mk.inj h).1, card_univ, ZMod.card]
  · have e : (univ.filter fun v : ZMod q × ZMod q => v.1 * x + v.2 * y = 1) =
        univ.image fun b : ZMod q => ((1 - b * y) / x, b) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · intro h
        exact ⟨b, by rw [div_eq_iff hx]; linear_combination -h, rfl⟩
      · rintro ⟨b', rfl, rfl⟩
        rw [div_mul_cancel₀ _ hx]
        ring
    rw [e, card_image_of_injective _ fun b b' h => (Prod.mk.inj h).2, card_univ, ZMod.card]

/-- Two points lie together on `q` lines if they are equal, on none if they are different but
in line with the origin, and on at most one otherwise. -/
theorem card_lines_through_two_le {z w : ZMod q × ZMod q} (hz : z ≠ 0) :
    (univ.filter fun v : ZMod q × ZMod q =>
        v.1 * z.1 + v.2 * z.2 = 1 ∧ v.1 * w.1 + v.2 * w.2 = 1).card ≤
      (if z = w then q else 0) + (if z.1 * w.2 - w.1 * z.2 ≠ 0 then 1 else 0) := by
  obtain ⟨x, y⟩ := z
  obtain ⟨x', y'⟩ := w
  -- Cramer's rule
  have cramer : ∀ v : ZMod q × ZMod q, v.1 * x + v.2 * y = 1 → v.1 * x' + v.2 * y' = 1 →
      (x * y' - x' * y) * v.1 = y' - y ∧ (x * y' - x' * y) * v.2 = x - x' := by
    rintro ⟨a, b⟩ h1 h2
    exact ⟨by linear_combination y' * h1 - y * h2, by linear_combination x * h2 - x' * h1⟩
  by_cases heq : (x, y) = (x', y')
  · rw [ite_eq_left heq]
    refine le_trans (le_trans (card_le_card ?_) (card_lines_through hz).le) (Nat.le_add_right _ _)
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact hv.1
  · rw [ite_eq_right heq, Nat.zero_add]
    by_cases hD : x * y' - x' * y = 0
    · rw [ite_eq_right (not_not.mpr hD), Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      rintro v - ⟨h1, h2⟩
      obtain ⟨c1, c2⟩ := cramer v h1 h2
      rw [hD, zero_mul] at c1 c2
      exact heq (Prod.ext (sub_eq_zero.mp c2.symm) (sub_eq_zero.mp c1.symm).symm)
    · rw [ite_eq_left hD, card_le_one]
      intro v hv v' hv'
      simp only [mem_filter, mem_univ, true_and] at hv hv'
      obtain ⟨c1, c2⟩ := cramer v hv.1 hv.2
      obtain ⟨c1', c2'⟩ := cramer v' hv'.1 hv'.2
      exact Prod.ext (mul_left_cancel₀ hD (c1.trans c1'.symm))
        (mul_left_cancel₀ hD (c2.trans c2'.symm))

/-! ## The two moments -/

/-- First moment: `∑ inc P v = q · |P|`. -/
theorem sum_inc {P : Finset (ZMod q × ZMod q)} (h0 : (0 : ZMod q × ZMod q) ∉ P) :
    ∑ v, inc P v = q * P.card :=
  calc ∑ v, inc P v
      = ∑ v : ZMod q × ZMod q, ∑ z ∈ P, if v.1 * z.1 + v.2 * z.2 = 1 then 1 else 0 := by
        simp only [inc, card_filter]
    _ = ∑ z ∈ P, ∑ v : ZMod q × ZMod q, if v.1 * z.1 + v.2 * z.2 = 1 then 1 else 0 :=
        sum_comm
    _ = ∑ _z ∈ P, q := sum_congr rfl fun z hz => by
        rw [← card_filter]
        exact card_lines_through (ne_of_mem_of_not_mem hz h0)
    _ = q * P.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Second moment: `∑ (inc P v) ^ 2` is at most `q · |P|` plus the number of ordered pairs of
points of `P` that are not in line with the origin. -/
theorem sum_inc_sq_le {P : Finset (ZMod q × ZMod q)} (h0 : (0 : ZMod q × ZMod q) ∉ P) :
    ∑ v, inc P v ^ 2 ≤
      q * P.card + ((P ×ˢ P).filter fun w => w.1.1 * w.2.2 - w.2.1 * w.1.2 ≠ 0).card := by
  have hsq : ∀ v : ZMod q × ZMod q, inc P v ^ 2 = ((P ×ˢ P).filter fun w =>
      v.1 * w.1.1 + v.2 * w.1.2 = 1 ∧ v.1 * w.2.1 + v.2 * w.2.2 = 1).card := by
    intro v
    rw [filter_product (fun z : ZMod q × ZMod q => v.1 * z.1 + v.2 * z.2 = 1)
      (fun z : ZMod q × ZMod q => v.1 * z.1 + v.2 * z.2 = 1), card_product, sq, inc]
  have hdiag : ((P ×ˢ P).filter fun w => w.1 = w.2).card ≤ P.card := by
    refine card_le_card_of_injOn (fun w => w.1) (fun w hw => ?_) (fun w hw w' hw' h => ?_)
    · exact (mem_product.mp (mem_filter.mp hw).1).1
    · have e := (mem_filter.mp hw).2
      have e' := (mem_filter.mp hw').2
      exact Prod.ext h (e.symm.trans (h.trans e'))
  calc ∑ v, inc P v ^ 2
      = ∑ v : ZMod q × ZMod q, ∑ w ∈ P ×ˢ P,
          if v.1 * w.1.1 + v.2 * w.1.2 = 1 ∧ v.1 * w.2.1 + v.2 * w.2.2 = 1 then 1 else 0 := by
        simp only [hsq, card_filter]
    _ = ∑ w ∈ P ×ˢ P, ∑ v : ZMod q × ZMod q,
          if v.1 * w.1.1 + v.2 * w.1.2 = 1 ∧ v.1 * w.2.1 + v.2 * w.2.2 = 1 then 1 else 0 :=
        sum_comm
    _ ≤ ∑ w ∈ P ×ˢ P, ((if w.1 = w.2 then q else 0) +
          (if w.1.1 * w.2.2 - w.2.1 * w.1.2 ≠ 0 then 1 else 0)) := sum_le_sum fun w hw => by
        rw [← card_filter]
        exact card_lines_through_two_le (ne_of_mem_of_not_mem (mem_product.mp hw).1 h0)
    _ = q * ((P ×ˢ P).filter fun w => w.1 = w.2).card +
          ((P ×ˢ P).filter fun w => w.1.1 * w.2.2 - w.2.1 * w.1.2 ≠ 0).card := by
        rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_comm, ← card_filter]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left q hdiag) _

/-! ## A set closed under multiplication -/

/-- In `H × H`, at least `|H| ^ 3` ordered pairs of points are in line with the origin. -/
theorem card_collinear_ge {H : Finset (ZMod q)} (h0 : (0 : ZMod q) ∉ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) (hinv : ∀ x ∈ H, x⁻¹ ∈ H) :
    H.card ^ 3 ≤ (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun w =>
      w.1.1 * w.2.2 - w.2.1 * w.1.2 = 0).card := by
  have hc : H.card ^ 3 = ((H ×ˢ H) ×ˢ H).card := by
    rw [card_product, card_product]
    ring
  rw [hc]
  refine card_le_card_of_injOn
    (fun t : (ZMod q × ZMod q) × ZMod q => (t.1, (t.2, t.2 * t.1.2 * t.1.1⁻¹))) ?_ ?_
  · rintro ⟨⟨x, y⟩, x'⟩ ht
    simp only [mem_coe, mem_product] at ht
    obtain ⟨⟨hx, hy⟩, hx'⟩ := ht
    have hx0 : x ≠ 0 := ne_of_mem_of_not_mem hx h0
    simp only [mem_coe, mem_filter, mem_product]
    refine ⟨⟨⟨hx, hy⟩, hx', hmul _ (hmul _ hx' _ hy) _ (hinv _ hx)⟩, ?_⟩
    field_simp
    ring
  · rintro ⟨⟨x, y⟩, x'⟩ - ⟨⟨a, b⟩, a'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, -⟩ := h
    rfl

/-- **The counting bound.** Let `H` be a set of `m` nonzero residues modulo the prime `q`,
closed under products and inverses. If `a x + b y = 1` has no solution with `a`, `b`, `x`, `y`
in `H`, then `m ^ 4 + 2 m (q - m) ^ 2 ≤ q ^ 2 (q - m)`; multiplied out,
`m ^ 4 + 2 m ^ 3 + 3 q ^ 2 m ≤ q ^ 3 + 4 q m ^ 2`. -/
theorem card_ineq {H : Finset (ZMod q)} (h0 : (0 : ZMod q) ∉ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) (hinv : ∀ x ∈ H, x⁻¹ ∈ H)
    (hempty : ∀ a ∈ H, ∀ b ∈ H, ∀ x ∈ H, ∀ y ∈ H, a * x + b * y ≠ 1) :
    H.card ^ 4 + 2 * H.card ^ 3 + 3 * q ^ 2 * H.card ≤ q ^ 3 + 4 * q * H.card ^ 2 := by
  have hP0 : (0 : ZMod q × ZMod q) ∉ H ×ˢ H := fun h => h0 (mem_product.mp h).1
  have hPc : (H ×ˢ H).card = H.card ^ 2 := by rw [card_product, sq]
  -- the two moments
  have hS1 := sum_inc hP0
  have hS2 : ∑ v, inc (H ×ˢ H) v ^ 2 + H.card ^ 3 ≤ q * H.card ^ 2 + H.card ^ 4 := by
    have h2 := sum_inc_sq_le hP0
    have h3 := card_collinear_ge h0 hmul hinv
    have h4 :
        (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun w => w.1.1 * w.2.2 - w.2.1 * w.1.2 = 0).card +
          (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun w => w.1.1 * w.2.2 - w.2.1 * w.1.2 ≠ 0).card =
        ((H ×ˢ H) ×ˢ (H ×ˢ H)).card :=
      card_filter_add_card_filter_not (s := (H ×ˢ H) ×ˢ (H ×ˢ H))
        (fun w => w.1.1 * w.2.2 - w.2.1 * w.1.2 = 0)
    have h5 : ((H ×ˢ H) ×ˢ (H ×ˢ H)).card = H.card ^ 4 := by
      rw [card_product, card_product]
      ring
    rw [hPc] at h2
    rw [h5] at h4
    omega
  rw [hPc] at hS1
  -- the lines `a x + b y = 1` with `a`, `b` in `H` are empty
  have hzero : ∀ v ∈ H ×ˢ H, inc (H ×ˢ H) v = 0 := by
    rintro ⟨a, b⟩ hv
    obtain ⟨ha, hb⟩ := mem_product.mp hv
    rw [inc, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨x, y⟩ hz
    obtain ⟨hx, hy⟩ := mem_product.mp hz
    exact hempty a ha b hb x hx y hy
  -- the lines `b y = 1` and `a x = 1` with `a`, `b` in `H` carry `|H|` points each
  have haxis1 : ∀ v ∈ ({0} : Finset (ZMod q)) ×ˢ H, inc (H ×ˢ H) v = H.card := by
    rintro ⟨a, b⟩ hv
    obtain ⟨ha, hb⟩ := mem_product.mp hv
    obtain rfl : a = 0 := mem_singleton.mp ha
    have hb0 : b ≠ 0 := ne_of_mem_of_not_mem hb h0
    have e : ((H ×ˢ H).filter fun z => (0, b).1 * z.1 + (0, b).2 * z.2 = 1) =
        H ×ˢ {b⁻¹} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_singleton, zero_mul, zero_add]
      constructor
      · rintro ⟨⟨hx, -⟩, h⟩
        exact ⟨hx, eq_inv_of_mul_eq_one_right h⟩
      · rintro ⟨hx, rfl⟩
        exact ⟨⟨hx, hinv b hb⟩, mul_inv_cancel₀ hb0⟩
    rw [inc, e, card_product, card_singleton, mul_one]
  have haxis2 : ∀ v ∈ H ×ˢ ({0} : Finset (ZMod q)), inc (H ×ˢ H) v = H.card := by
    rintro ⟨a, b⟩ hv
    obtain ⟨ha, hb⟩ := mem_product.mp hv
    obtain rfl : b = 0 := mem_singleton.mp hb
    have ha0 : a ≠ 0 := ne_of_mem_of_not_mem ha h0
    have e : ((H ×ˢ H).filter fun z => (a, 0).1 * z.1 + (a, 0).2 * z.2 = 1) =
        {a⁻¹} ×ˢ H := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_singleton, zero_mul, add_zero]
      constructor
      · rintro ⟨⟨-, hy⟩, h⟩
        exact ⟨eq_inv_of_mul_eq_one_right h, hy⟩
      · rintro ⟨rfl, hy⟩
        exact ⟨⟨hinv a ha, hy⟩, mul_inv_cancel₀ ha0⟩
    rw [inc, e, card_product, card_singleton, one_mul]
  have hd1 : Disjoint (H ×ˢ H) (({0} : Finset (ZMod q)) ×ˢ H) := by
    rw [disjoint_left]
    intro v hv hv'
    exact h0 (mem_singleton.mp (mem_product.mp hv').1 ▸ (mem_product.mp hv).1)
  have hd2 : Disjoint (H ×ˢ H ∪ ({0} : Finset (ZMod q)) ×ˢ H)
      (H ×ˢ ({0} : Finset (ZMod q))) := by
    rw [disjoint_left]
    intro v hv hv'
    have hv2 : v.2 ∈ H := by
      rcases mem_union.mp hv with h | h
      · exact (mem_product.mp h).2
      · exact (mem_product.mp h).2
    exact h0 (mem_singleton.mp (mem_product.mp hv').2 ▸ hv2)
  have hc1 : ((({0} : Finset (ZMod q)) ×ˢ H).card : ℤ) = H.card := by
    rw [card_product, card_singleton, one_mul]
  have hc2 : ((H ×ˢ ({0} : Finset (ZMod q))).card : ℤ) = H.card := by
    rw [card_product, card_singleton, mul_one]
  -- the sum of squared deviations, in whole numbers
  generalize H.card = m at hS1 hS2 hPc haxis1 haxis2 hc1 hc2 ⊢
  have hS1' : (∑ v, (inc (H ×ˢ H) v : ℤ)) = q * (m : ℤ) ^ 2 := by exact_mod_cast hS1
  have hS2' : (∑ v, (inc (H ×ˢ H) v : ℤ) ^ 2) + (m : ℤ) ^ 3 ≤
      q * (m : ℤ) ^ 2 + (m : ℤ) ^ 4 := by
    exact_mod_cast hS2
  have hT : ∑ v, ((q : ℤ) * inc (H ×ˢ H) v - (m : ℤ) ^ 2) ^ 2 =
      (q : ℤ) ^ 2 * ∑ v, (inc (H ×ˢ H) v : ℤ) ^ 2
        - 2 * q * (m : ℤ) ^ 2 * ∑ v, (inc (H ×ˢ H) v : ℤ)
        + (q : ℤ) ^ 2 * (m : ℤ) ^ 4 := by
    calc ∑ v, ((q : ℤ) * inc (H ×ˢ H) v - (m : ℤ) ^ 2) ^ 2
        = ∑ v, ((q : ℤ) ^ 2 * (inc (H ×ˢ H) v : ℤ) ^ 2
            - 2 * q * (m : ℤ) ^ 2 * inc (H ×ˢ H) v + (m : ℤ) ^ 4) :=
          sum_congr rfl fun v _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ,
          Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast
        ring
  have hL : (m : ℤ) ^ 2 * (m : ℤ) ^ 4 + m * ((q : ℤ) * m - (m : ℤ) ^ 2) ^ 2
      + m * ((q : ℤ) * m - (m : ℤ) ^ 2) ^ 2 ≤
      ∑ v, ((q : ℤ) * inc (H ×ˢ H) v - (m : ℤ) ^ 2) ^ 2 := by
    calc (m : ℤ) ^ 2 * (m : ℤ) ^ 4 + m * ((q : ℤ) * m - (m : ℤ) ^ 2) ^ 2
          + m * ((q : ℤ) * m - (m : ℤ) ^ 2) ^ 2
        = ∑ _v ∈ H ×ˢ H, (m : ℤ) ^ 4
          + ∑ _v ∈ ({0} : Finset (ZMod q)) ×ˢ H, ((q : ℤ) * m - (m : ℤ) ^ 2) ^ 2
          + ∑ _v ∈ H ×ˢ ({0} : Finset (ZMod q)), ((q : ℤ) * m - (m : ℤ) ^ 2) ^ 2 := by
          rw [sum_const, sum_const, sum_const, hPc, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
            hc1, hc2]
          push_cast
          rfl
      _ = ∑ v ∈ H ×ˢ H, ((q : ℤ) * inc (H ×ˢ H) v - (m : ℤ) ^ 2) ^ 2
          + ∑ v ∈ ({0} : Finset (ZMod q)) ×ˢ H,
              ((q : ℤ) * inc (H ×ˢ H) v - (m : ℤ) ^ 2) ^ 2
          + ∑ v ∈ H ×ˢ ({0} : Finset (ZMod q)),
              ((q : ℤ) * inc (H ×ˢ H) v - (m : ℤ) ^ 2) ^ 2 := by
          congr 1
          · congr 1
            · exact sum_congr rfl fun v hv => by rw [hzero v hv]; push_cast; ring
            · exact sum_congr rfl fun v hv => by rw [haxis1 v hv]
          · exact sum_congr rfl fun v hv => by rw [haxis2 v hv]
      _ = ∑ v ∈ (H ×ˢ H ∪ ({0} : Finset (ZMod q)) ×ˢ H) ∪
              H ×ˢ ({0} : Finset (ZMod q)),
            ((q : ℤ) * inc (H ×ˢ H) v - (m : ℤ) ^ 2) ^ 2 := by
          rw [sum_union hd2, sum_union hd1]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => sq_nonneg _
  have hmain : (m : ℤ) ^ 2 * ((m : ℤ) ^ 4 + 2 * (m : ℤ) ^ 3 + 3 * (q : ℤ) ^ 2 * m) ≤
      (m : ℤ) ^ 2 * ((q : ℤ) ^ 3 + 4 * q * (m : ℤ) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hS2' (sq_nonneg (q : ℤ))
    rw [hT, hS1'] at hL
    nlinarith
  rcases Nat.eq_zero_or_pos m with rfl | hc
  · simp
  · have hm2 : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
    have := le_of_mul_le_mul_left hmain hm2
    exact_mod_cast this

end Lines

/-! ## The `p`-th powers -/

open Lines in
/-- **The inequality behind the bound.** If the prime `q` is restrictive for the odd exponent
`p`, then, with `t = q - 1`,
`t ^ 4 + 2 p t ^ 3 + 3 p ^ 3 q ^ 2 t ≤ p ^ 4 q ^ 3 + 4 p ^ 2 q t ^ 2`. -/
theorem lines_ineq_of_restrictive {p q : ℕ} (hp : Odd p) (hq : q.Prime)
    (h : Restrictive p q) :
    (q - 1) ^ 4 + 2 * p * (q - 1) ^ 3 + 3 * p ^ 3 * q ^ 2 * (q - 1) ≤
      p ^ 4 * q ^ 3 + 4 * p ^ 2 * q * (q - 1) ^ 2 := by
  have : Fact q.Prime := ⟨hq⟩
  classical
  -- the nonzero `p`-th powers
  set S : Finset (ZMod q) := univ.filter fun u => u ≠ 0 with hS
  set H : Finset (ZMod q) := S.image (· ^ p) with hH
  have hmem : ∀ x, x ∈ H ↔ ∃ u : ZMod q, u ≠ 0 ∧ u ^ p = x := by
    intro x
    simp [hH, hS]
  have h0 : (0 : ZMod q) ∉ H := by
    rw [hmem]
    rintro ⟨u, hu, hu0⟩
    exact hu (pow_eq_zero_iff hp.pos.ne' |>.mp hu0)
  have hmul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H := by
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := (hmem x).mp hx
    obtain ⟨v, hv, rfl⟩ := (hmem y).mp hy
    exact (hmem _).mpr ⟨u * v, mul_ne_zero hu hv, mul_pow u v p⟩
  have hinv : ∀ x ∈ H, x⁻¹ ∈ H := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := (hmem x).mp hx
    exact (hmem _).mpr ⟨u⁻¹, inv_ne_zero hu, inv_pow u p⟩
  have hempty : ∀ a ∈ H, ∀ b ∈ H, ∀ x ∈ H, ∀ y ∈ H, a * x + b * y ≠ 1 := by
    intro a ha b hb x hx y hy e
    obtain ⟨u, hu, rfl⟩ := (hmem a).mp ha
    obtain ⟨v, hv, rfl⟩ := (hmem b).mp hb
    obtain ⟨s, hs, rfl⟩ := (hmem x).mp hx
    obtain ⟨t, ht, rfl⟩ := (hmem y).mp hy
    have h1 := h (u * s) (v * t) (-1) (by rw [mul_pow, mul_pow, hp.neg_pow, one_pow, e]; ring)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu hs) (mul_ne_zero hv ht))
      (neg_ne_zero.mpr one_ne_zero) h1
  have hcount := card_ineq h0 hmul hinv hempty
  -- a residue has at most `p` `p`-th roots
  have hSc : S.card = q - 1 := by
    rw [hS, filter_ne' univ (0 : ZMod q), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have hfib : S.card ≤ p * H.card := by
    refine card_le_mul_card_image S p fun c _ => ?_
    refine le_trans (card_le_card ?_)
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots p c))
    intro u hu
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hp.pos]
    exact (mem_filter.mp hu).2
  rw [hSc] at hfib
  -- the inequality for `M = p |H|`, and then for `t = q - 1 ≤ M`
  generalize H.card = m at hcount hfib
  generalize q - 1 = t at hfib ⊢
  zify at hcount hfib ⊢
  have hM : ((p : ℤ) * m) ^ 4 + 2 * p * ((p : ℤ) * m) ^ 3 + 3 * (q : ℤ) ^ 2 * p ^ 3 * (p * m)
      - 4 * q * p ^ 2 * ((p : ℤ) * m) ^ 2 ≤ p ^ 4 * (q : ℤ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hcount (pow_nonneg (Nat.cast_nonneg p) 4)
    linarith
  have key : (((p : ℤ) * m) ^ 4 + 2 * p * ((p : ℤ) * m) ^ 3
      + 3 * (q : ℤ) ^ 2 * p ^ 3 * (p * m)
      - 4 * q * p ^ 2 * ((p : ℤ) * m) ^ 2)
      - ((t : ℤ) ^ 4 + 2 * p * (t : ℤ) ^ 3 + 3 * (q : ℤ) ^ 2 * p ^ 3 * t
        - 4 * q * p ^ 2 * (t : ℤ) ^ 2) =
      ((p : ℤ) * m - t) * ((((p : ℤ) * m) ^ 3 + ((p : ℤ) * m) ^ 2 * t + (p : ℤ) * m * t ^ 2
        + (t : ℤ) ^ 3) + p * (((p : ℤ) * m - q * p) ^ 2 + ((t : ℤ) - q * p) ^ 2
        + ((p : ℤ) * m + t - q * p) ^ 2)) := by ring
  have hnn : 0 ≤ ((p : ℤ) * m - t) * ((((p : ℤ) * m) ^ 3 + ((p : ℤ) * m) ^ 2 * t
      + (p : ℤ) * m * t ^ 2 + (t : ℤ) ^ 3) + p * (((p : ℤ) * m - q * p) ^ 2
      + ((t : ℤ) - q * p) ^ 2 + ((p : ℤ) * m + t - q * p) ^ 2)) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- **A bound of order `p ^ 4`.** For an odd exponent `p`, every restrictive prime `q` is at
most `p⁴ - 3p³ + 4p² - 2p + 4`. (Written without subtraction.) -/
theorem add_le_pow_four_of_restrictive {p q : ℕ} (hp : Odd p) (hq : q.Prime)
    (h : Restrictive p q) : q + 3 * p ^ 3 + 2 * p ≤ p ^ 4 + 4 * p ^ 2 + 4 := by
  have hineq := lines_ineq_of_restrictive hp hq h
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by have := hq.one_le; omega⟩
  rw [Nat.add_sub_cancel] at hineq
  obtain ⟨k, rfl⟩ := hp
  zify at hineq hlt
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- `p = 1`
    norm_num at hineq hlt
    have h1 : (4 : ℤ) ≤ t := by linarith
    nlinarith [mul_le_mul h1 h1 (by norm_num) (by positivity), sq_nonneg ((t : ℤ) ^ 2 - 4)]
  · -- `p = 2 j + 3`
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    push_cast at hineq hlt
    -- with `x = p` and `c = x⁴ - 3x³ + 4x² - 2x`, we have `t ≥ c + 4`
    set x : ℤ := 2 * ((j : ℤ) + 1) + 1 with hx
    set c : ℤ := x ^ 4 - 3 * x ^ 3 + 4 * x ^ 2 - 2 * x with hc
    have ht : c + 4 ≤ t := by rw [hc]; linarith
    have hj : (0 : ℤ) ≤ j := Nat.cast_nonneg j
    have F1 : 3 * x ^ 4 - 6 * x ^ 3 + 4 * x ^ 2 + 3 ≤ 4 * c := by
      rw [hc, hx, ← sub_nonneg]
      ring_nf
      positivity
    have F2 : 3 * x ^ 4 - 3 * x ^ 3 ≤ 6 * c := by
      rw [hc, hx, ← sub_nonneg]
      ring_nf
      positivity
    have F3 : x ^ 4 ≤ 3 * c := by
      rw [hc, hx, ← sub_nonneg]
      ring_nf
      positivity
    have hx4 : 0 ≤ x ^ 4 := by positivity
    have ht0 : (0 : ℤ) ≤ t := Nat.cast_nonneg t
    have P1 : 4 * (t : ℤ) ^ 3 ≤ ((t : ℤ) - c) * (t : ℤ) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have P2 : (3 * x ^ 4 - 6 * x ^ 3 + 4 * x ^ 2) * (t : ℤ) ^ 2 ≤
        (4 * (t : ℤ) - 19) * (t : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have P3 : (3 * x ^ 4 - 3 * x ^ 3) * (t : ℤ) ≤ 6 * (t : ℤ) * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht0
    have P4 : x ^ 4 ≤ (t : ℤ) * t := by nlinarith
    -- the inequality says `t³ (t - c) ≤ (3x⁴ - 6x³ + 4x²) t² + (3x⁴ - 3x³) t + x⁴`
    have e : ((t : ℤ) ^ 4 + 2 * x * (t : ℤ) ^ 3 + 3 * x ^ 3 * ((t : ℤ) + 1) ^ 2 * t)
        - (x ^ 4 * ((t : ℤ) + 1) ^ 3 + 4 * x ^ 2 * ((t : ℤ) + 1) * (t : ℤ) ^ 2) =
        ((t : ℤ) - c) * (t : ℤ) ^ 3 - (3 * x ^ 4 - 6 * x ^ 3 + 4 * x ^ 2) * (t : ℤ) ^ 2
          - (3 * x ^ 4 - 3 * x ^ 3) * t - x ^ 4 := by
      rw [hc]
      ring
    nlinarith

/-- The same bound with subtraction in the natural numbers (`p ^ 4 ≥ 3 p ^ 3` for `p ≥ 3`). -/
theorem le_pow_four_of_restrictive {p q : ℕ} (hp : Odd p) (hq : q.Prime)
    (h : Restrictive p q) : q ≤ p ^ 4 + 4 * p ^ 2 + 4 - 3 * p ^ 3 - 2 * p := by
  have := add_le_pow_four_of_restrictive hp hq h
  omega

/-- For an odd exponent `p`, no prime above `p⁴ - 3p³ + 4p² - 2p + 4` is restrictive. -/
theorem not_restrictive_of_pow_four_lt {p q : ℕ} (hp : Odd p) (hq : q.Prime)
    (h : p ^ 4 + 4 * p ^ 2 + 4 < q + 3 * p ^ 3 + 2 * p) : ¬Restrictive p q :=
  fun hr => absurd (add_le_pow_four_of_restrictive hp hq hr) (not_le.mpr h)

end Fermat
