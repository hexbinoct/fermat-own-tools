import Fermat.Seven.Triple.Basic
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Division with remainder for the numbers with three components

> **Theorem** (`div_rem`). For `x` and `y ≠ 0` there are `q`, `r` with `x = q·y + r` and
> `|Nm r| < |Nm y|`.

So Euclid's algorithm runs on the triples of `Fermat/Seven/Triple/Basic.lean`, exactly as on the
integers, and every ideal is principal. The result is classical: in the usual language, the
real cubic field of conductor 7 (discriminant 49) is norm-Euclidean (recalled, not checked
against a source here). The proof below was derived from scratch and is built from whole numbers
only: no real numbers, no number fields, no polynomials.

## The proof

1. **Scale to integers.** With `n = Nm y ≠ 0` and `adj y = sh y · sh (sh y)` we have
   `y · adj y = n` (`mul_adj`). Put `g = x · adj y`. If `k` is such that
   `T (g − n·k) < 3n²`, then `r = x − k·y` satisfies `r · adj y = g − n·k`, so by the inequality
   of the means (`amgm`, `Nm_sq_lt`) `Nm(r)²·n⁴ < n⁶`.
2. **Covering** (`exists_small`). For `m > 0`, write each component of `g` as `m·qᵢ + rᵢ` with
   `0 ≤ rᵢ < m`, and let `jᵢ ∈ {0, 1, 2, 3}` be the quarter of `[0, m]` that contains `rᵢ`
   (`exists_cell`). For each of the 64 cells `j` a table (`shifts`, computed by
   `experiments/path_u_three.py`) gives a shift `e ∈ {0, 1}³` such that `T` is at most `45/16`
   at the eight corners `(jᵢ + εᵢ)/4 − eᵢ` of the cell moved by `e`: 512 numerical facts,
   checked by `decide` (`cells_ok`). The form `T` is convex in each coordinate
   (`T_convex_a`, `T_convex_b`, `T_convex_c`: on an interval it is at most the larger of its two
   end values, because the coefficient of the square is `5 > 0`), so on the whole cell it is at
   most its largest corner value (`T_box`). In integers: `16·T(r − m·e) ≤ 45·m² < 48·m²`.

**The margin.** The argument gives `T ≤ (45/16)·m²`, hence `|Nm r| ≤ (45/48)^(3/2)·|Nm y|`,
about `0.91·|Nm y|`. Cells of side `1/2` or `1/3` are not enough (worst corner values `19/4` and
`34/9`, computed).

The last section packages the result as an instance of Mathlib's `EuclideanDomain`, from which
`IsPrincipalIdealRing R3` follows.
-/

namespace Fermat.Seven.Triple

/-! ### The form `T` on a box is largest at a corner -/

/-- Convexity in the first coordinate. -/
theorem T_convex_a {l u h b c K : ℤ} (hl : l ≤ u) (hu : u ≤ h) (hlh : l < h)
    (h1 : T ⟨l, b, c⟩ ≤ K) (h2 : T ⟨h, b, c⟩ ≤ K) : T ⟨u, b, c⟩ ≤ K := by
  have e : T ⟨u, b, c⟩ * (h - l) =
      T ⟨l, b, c⟩ * (h - u) + T ⟨h, b, c⟩ * (u - l) - 5 * ((u - l) * (h - u) * (h - l)) := by
    simp only [T]; ring
  have p := mul_nonneg (mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hu)) (sub_nonneg.2 hlh.le)
  have q1 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hu)
  have q2 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hl)
  have q : T ⟨u, b, c⟩ * (h - l) ≤ K * (h - l) := by nlinarith
  exact le_of_mul_le_mul_right q (sub_pos.2 hlh)

/-- Convexity in the second coordinate. -/
theorem T_convex_b {l u h a c K : ℤ} (hl : l ≤ u) (hu : u ≤ h) (hlh : l < h)
    (h1 : T ⟨a, l, c⟩ ≤ K) (h2 : T ⟨a, h, c⟩ ≤ K) : T ⟨a, u, c⟩ ≤ K := by
  have e : T ⟨a, u, c⟩ * (h - l) =
      T ⟨a, l, c⟩ * (h - u) + T ⟨a, h, c⟩ * (u - l) - 5 * ((u - l) * (h - u) * (h - l)) := by
    simp only [T]; ring
  have p := mul_nonneg (mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hu)) (sub_nonneg.2 hlh.le)
  have q1 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hu)
  have q2 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hl)
  have q : T ⟨a, u, c⟩ * (h - l) ≤ K * (h - l) := by nlinarith
  exact le_of_mul_le_mul_right q (sub_pos.2 hlh)

/-- Convexity in the third coordinate. -/
theorem T_convex_c {l u h a b K : ℤ} (hl : l ≤ u) (hu : u ≤ h) (hlh : l < h)
    (h1 : T ⟨a, b, l⟩ ≤ K) (h2 : T ⟨a, b, h⟩ ≤ K) : T ⟨a, b, u⟩ ≤ K := by
  have e : T ⟨a, b, u⟩ * (h - l) =
      T ⟨a, b, l⟩ * (h - u) + T ⟨a, b, h⟩ * (u - l) - 5 * ((u - l) * (h - u) * (h - l)) := by
    simp only [T]; ring
  have p := mul_nonneg (mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hu)) (sub_nonneg.2 hlh.le)
  have q1 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hu)
  have q2 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hl)
  have q : T ⟨a, b, u⟩ * (h - l) ≤ K * (h - l) := by nlinarith
  exact le_of_mul_le_mul_right q (sub_pos.2 hlh)

/-- **On a box of side `m` the form `T` is at most its largest corner value.** The box has the
corners `((c₁ + ε₁)·m, (c₂ + ε₂)·m, (c₃ + ε₃)·m)`, `εᵢ ∈ {0, 1}`. -/
theorem T_box {m : ℤ} (hm : 0 < m) {c1 c2 c3 K : ℤ}
    (hc : ∀ ε1 < 2, ∀ ε2 < 2, ∀ ε3 < 2,
      T ⟨c1 + ((ε1 : ℕ) : ℤ), c2 + ((ε2 : ℕ) : ℤ), c3 + ((ε3 : ℕ) : ℤ)⟩ ≤ K)
    {d1 d2 d3 : ℤ} (l1 : c1 * m ≤ d1) (u1 : d1 ≤ (c1 + 1) * m) (l2 : c2 * m ≤ d2)
    (u2 : d2 ≤ (c2 + 1) * m) (l3 : c3 * m ≤ d3) (u3 : d3 ≤ (c3 + 1) * m) :
    T ⟨d1, d2, d3⟩ ≤ K * m ^ 2 := by
  have sc : ∀ p q r : ℤ, T ⟨p * m, q * m, r * m⟩ = T ⟨p, q, r⟩ * m ^ 2 := by
    intro p q r; simp only [T]; ring
  have hm2 : (0 : ℤ) ≤ m ^ 2 := by positivity
  -- the eight corners
  have corner : ∀ ε1 < 2, ∀ ε2 < 2, ∀ ε3 < 2,
      T ⟨(c1 + ((ε1 : ℕ) : ℤ)) * m, (c2 + ((ε2 : ℕ) : ℤ)) * m, (c3 + ((ε3 : ℕ) : ℤ)) * m⟩ ≤
        K * m ^ 2 := by
    intro ε1 h1 ε2 h2 ε3 h3
    rw [sc]
    exact mul_le_mul_of_nonneg_right (hc ε1 h1 ε2 h2 ε3 h3) hm2
  have lt1 : (c1 + ((0 : ℕ) : ℤ)) * m < (c1 + ((1 : ℕ) : ℤ)) * m := by push_cast; linarith
  have lt2 : (c2 + ((0 : ℕ) : ℤ)) * m < (c2 + ((1 : ℕ) : ℤ)) * m := by push_cast; linarith
  have lt3 : (c3 + ((0 : ℕ) : ℤ)) * m < (c3 + ((1 : ℕ) : ℤ)) * m := by push_cast; linarith
  have l1' : (c1 + ((0 : ℕ) : ℤ)) * m ≤ d1 := by push_cast; linarith
  have u1' : d1 ≤ (c1 + ((1 : ℕ) : ℤ)) * m := by push_cast; linarith
  have l2' : (c2 + ((0 : ℕ) : ℤ)) * m ≤ d2 := by push_cast; linarith
  have u2' : d2 ≤ (c2 + ((1 : ℕ) : ℤ)) * m := by push_cast; linarith
  have l3' : (c3 + ((0 : ℕ) : ℤ)) * m ≤ d3 := by push_cast; linarith
  have u3' : d3 ≤ (c3 + ((1 : ℕ) : ℤ)) * m := by push_cast; linarith
  -- first coordinate
  have s1 : ∀ ε2 < 2, ∀ ε3 < 2,
      T ⟨d1, (c2 + ((ε2 : ℕ) : ℤ)) * m, (c3 + ((ε3 : ℕ) : ℤ)) * m⟩ ≤ K * m ^ 2 := by
    intro ε2 h2 ε3 h3
    exact T_convex_a l1' u1' lt1 (corner 0 (by decide) ε2 h2 ε3 h3)
      (corner 1 (by decide) ε2 h2 ε3 h3)
  -- second coordinate
  have s2 : ∀ ε3 < 2, T ⟨d1, d2, (c3 + ((ε3 : ℕ) : ℤ)) * m⟩ ≤ K * m ^ 2 := by
    intro ε3 h3
    exact T_convex_b l2' u2' lt2 (s1 0 (by decide) ε3 h3) (s1 1 (by decide) ε3 h3)
  -- third coordinate
  exact T_convex_c l3' u3' lt3 (s2 0 (by decide)) (s2 1 (by decide))

/-! ### The 64 cells -/

/-- For each cell `j = (j₁, j₂, j₃)` of side `1/4` (listed with `j₃` running fastest), a whole
shift that brings the cell within `T ≤ 45/16` of the origin. Computed by `cells(4)` in
`experiments/path_u_three.py`. -/
def shifts : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 0), (0, 0, 0), (0, 0, 1), (0, 0, 1),
   (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 1),
   (0, 1, 0), (0, 0, 0), (0, 1, 1), (0, 1, 1),
   (0, 1, 0), (0, 1, 0), (0, 1, 1), (0, 1, 1),
   (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 1),
   (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 1),
   (0, 0, 0), (0, 0, 0), (1, 1, 1), (1, 1, 1),
   (0, 1, 0), (0, 1, 0), (1, 1, 1), (0, 1, 1),
   (1, 0, 0), (0, 0, 0), (1, 0, 1), (1, 0, 1),
   (0, 0, 0), (0, 0, 0), (1, 1, 1), (1, 1, 1),
   (1, 1, 0), (1, 1, 1), (1, 1, 1), (1, 1, 1),
   (1, 1, 0), (1, 1, 1), (1, 1, 1), (1, 1, 1),
   (1, 0, 0), (1, 0, 0), (1, 0, 1), (1, 0, 1),
   (1, 0, 0), (1, 0, 0), (1, 1, 1), (1, 0, 1),
   (1, 1, 0), (1, 1, 1), (1, 1, 1), (1, 1, 1),
   (1, 1, 0), (1, 1, 0), (1, 1, 1), (1, 1, 1)]

/-- The shift of the cell `(j₁, j₂, j₃)`. -/
def shift (j1 j2 j3 : ℕ) : ℤ × ℤ × ℤ := shifts.getD (16 * j1 + 4 * j2 + j3) (0, 0, 0)

/-- **The 64 cells, 8 corners each**: with the shift of the table, `T ≤ 45` at every corner (in
units of a quarter, so `T ≤ 45/16` in the original scale). -/
theorem cells_ok : ∀ j1 < 4, ∀ j2 < 4, ∀ j3 < 4, ∀ ε1 < 2, ∀ ε2 < 2, ∀ ε3 < 2,
    T ⟨((j1 : ℕ) : ℤ) - 4 * (shift j1 j2 j3).1 + ((ε1 : ℕ) : ℤ),
       ((j2 : ℕ) : ℤ) - 4 * (shift j1 j2 j3).2.1 + ((ε2 : ℕ) : ℤ),
       ((j3 : ℕ) : ℤ) - 4 * (shift j1 j2 j3).2.2 + ((ε3 : ℕ) : ℤ)⟩ ≤ 45 := by
  decide

/-- A remainder `0 ≤ r < m` lies in one of the four quarters of `[0, m]`. -/
theorem exists_cell {r m : ℤ} (h0 : 0 ≤ r) (h1 : r < m) :
    ∃ j : ℕ, j < 4 ∧ (j : ℤ) * m ≤ 4 * r ∧ 4 * r ≤ ((j : ℤ) + 1) * m := by
  by_cases c1 : 4 * r < m
  · exact ⟨0, by decide, by push_cast; linarith, by push_cast; linarith⟩
  by_cases c2 : 4 * r < 2 * m
  · exact ⟨1, by decide, by push_cast; linarith, by push_cast; linarith⟩
  by_cases c3 : 4 * r < 3 * m
  · exact ⟨2, by decide, by push_cast; linarith, by push_cast; linarith⟩
  · exact ⟨3, by decide, by push_cast; linarith, by push_cast; linarith⟩

/-! ### Covering -/

/-- **Covering.** Every number is within `T < 3m²` of a multiple of the whole number `m > 0`. -/
theorem exists_small (g : R3) {m : ℤ} (hm : 0 < m) :
    ∃ k : R3, T (g - (m : R3) * k) < 3 * m ^ 2 := by
  have ea := Int.emod_add_mul_ediv g.a m
  have eb := Int.emod_add_mul_ediv g.b m
  have ec := Int.emod_add_mul_ediv g.c m
  obtain ⟨j1, hj1, la, ua⟩ := exists_cell (Int.emod_nonneg g.a hm.ne') (Int.emod_lt_of_pos g.a hm)
  obtain ⟨j2, hj2, lb, ub⟩ := exists_cell (Int.emod_nonneg g.b hm.ne') (Int.emod_lt_of_pos g.b hm)
  obtain ⟨j3, hj3, lc, uc⟩ := exists_cell (Int.emod_nonneg g.c hm.ne') (Int.emod_lt_of_pos g.c hm)
  generalize g.a % m = ra at ea la ua
  generalize g.b % m = rb at eb lb ub
  generalize g.c % m = rc at ec lc uc
  generalize g.a / m = qa at ea
  generalize g.b / m = qb at eb
  generalize g.c / m = qc at ec
  have key := cells_ok j1 hj1 j2 hj2 j3 hj3
  generalize shift j1 j2 j3 = e at key
  obtain ⟨e1, e2, e3⟩ := e
  simp only at key
  refine ⟨⟨qa + e1, qb + e2, qc + e3⟩, ?_⟩
  have e0 : g - (m : R3) * ⟨qa + e1, qb + e2, qc + e3⟩ =
      ⟨ra - m * e1, rb - m * e2, rc - m * e3⟩ := by
    ext <;> simp only [sub_a, sub_b, sub_c, intCast_mul_a, intCast_mul_b, intCast_mul_c] <;>
      linarith
  have box : T ⟨4 * (ra - m * e1), 4 * (rb - m * e2), 4 * (rc - m * e3)⟩ ≤ 45 * m ^ 2 :=
    T_box hm key (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have e16 : T ⟨4 * (ra - m * e1), 4 * (rb - m * e2), 4 * (rc - m * e3)⟩ =
      16 * T ⟨ra - m * e1, rb - m * e2, rc - m * e3⟩ := by
    simp only [T]; ring
  have hm2 : 0 < m ^ 2 := by positivity
  rw [e0]
  linarith

/-- Covering, for a whole number `n ≠ 0` of either sign. -/
theorem exists_small' (g : R3) {n : ℤ} (hn : n ≠ 0) :
    ∃ k : R3, T (g - (n : R3) * k) < 3 * n ^ 2 := by
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨k, hk⟩ := exists_small g (m := -n) (by linarith)
    refine ⟨-k, ?_⟩
    have e : g - (n : R3) * -k = g - ((-n : ℤ) : R3) * k := by
      rw [Int.cast_neg]; ring
    rw [e]
    calc T (g - ((-n : ℤ) : R3) * k) < 3 * (-n) ^ 2 := hk
      _ = 3 * n ^ 2 := by ring
  · exact exists_small g h

/-! ### Division with remainder -/

/-- **Division with remainder**, with the squares of the norms. -/
theorem div_rem_sq (x : R3) {y : R3} (hy : y ≠ 0) :
    ∃ q r : R3, x = q * y + r ∧ Nm r ^ 2 < Nm y ^ 2 := by
  have hn : Nm y ≠ 0 := Nm_ne_zero hy
  obtain ⟨k, hk⟩ := exists_small' (x * adj y) hn
  refine ⟨k, x - k * y, by ring, ?_⟩
  have e1 : (x - k * y) * adj y = x * adj y - (Nm y : R3) * k := by
    rw [← mul_adj y]; ring
  have e2 : Nm (x - k * y) * Nm y ^ 2 = Nm (x * adj y - (Nm y : R3) * k) := by
    rw [← e1, Nm_mul, Nm_adj]
  have h1 := Nm_sq_lt hk
  rw [← e2] at h1
  have h2 : Nm (x - k * y) ^ 2 * Nm y ^ 4 < Nm y ^ 2 * Nm y ^ 4 := by
    calc Nm (x - k * y) ^ 2 * Nm y ^ 4 = (Nm (x - k * y) * Nm y ^ 2) ^ 2 := by ring
      _ < Nm y ^ 6 := h1
      _ = Nm y ^ 2 * Nm y ^ 4 := by ring
  exact lt_of_mul_lt_mul_right h2 (by positivity)

/-- **Division with remainder.** -/
theorem div_rem (x : R3) {y : R3} (hy : y ≠ 0) :
    ∃ q r : R3, x = q * y + r ∧ (Nm r).natAbs < (Nm y).natAbs := by
  obtain ⟨q, r, h1, h2⟩ := div_rem_sq x hy
  exact ⟨q, r, h1, Int.natAbs_lt_iff_sq_lt.mpr h2⟩

/-- Division with remainder, with absolute values. -/
theorem div_rem_abs (x : R3) {y : R3} (hy : y ≠ 0) :
    ∃ q r : R3, x = q * y + r ∧ |Nm r| < |Nm y| := by
  obtain ⟨q, r, h1, h2⟩ := div_rem_sq x hy
  exact ⟨q, r, h1, sq_lt_sq.mp h2⟩

/-! ### As an instance of Mathlib's `EuclideanDomain` -/

open Classical in
/-- The quotient of a division with remainder (chosen; `0` when dividing by `0`). -/
noncomputable def quot (x y : R3) : R3 :=
  if h : y = 0 then 0 else (div_rem x h).choose

/-- The remainder of a division with remainder. -/
noncomputable def rem (x y : R3) : R3 := x - y * quot x y

theorem Nm_rem_lt (x : R3) {y : R3} (hy : y ≠ 0) : (Nm (rem x y)).natAbs < (Nm y).natAbs := by
  obtain ⟨r, h1, h2⟩ := (div_rem x hy).choose_spec
  have hq : quot x y = (div_rem x hy).choose := by simp [quot, hy]
  have e : rem x y = r := by
    rw [rem, hq]
    linear_combination h1
  rw [e]
  exact h2

noncomputable instance : EuclideanDomain R3 where
  quotient := quot
  quotient_zero x := by simp [quot]
  remainder := rem
  quotient_mul_add_remainder_eq x y := by rw [rem]; ring
  r x y := (Nm x).natAbs < (Nm y).natAbs
  r_wellFounded := InvImage.wf (fun x : R3 => (Nm x).natAbs) Nat.lt_wfRel.wf
  remainder_lt x {y} hy := Nm_rem_lt x hy
  mul_left_not_lt x {y} hy := by
    have h1 : 0 < (Nm y).natAbs := Int.natAbs_pos.mpr (Nm_ne_zero hy)
    rw [Nm_mul, Int.natAbs_mul, not_lt]
    exact Nat.le_mul_of_pos_right _ h1

/-- Every ideal of these numbers is principal. -/
instance : IsPrincipalIdealRing R3 := EuclideanDomain.instIsPrincipalIdealRing

/-- Hence factorisation into primes is unique. -/
example : UniqueFactorizationMonoid R3 := inferInstance

example : IsDomain R3 := inferInstance
example : (7 : R3) = ⟨-7, -7, -7⟩ := by decide

end Fermat.Seven.Triple

#print axioms Fermat.Seven.Triple.div_rem
#print axioms Fermat.Seven.Triple.exists_small
#print axioms Fermat.Seven.Triple.instEuclideanDomainR3
