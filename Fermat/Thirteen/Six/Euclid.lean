import Fermat.Thirteen.Six.Basic
import Fermat.Thirteen.Six.CellsAll
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Division with remainder for the numbers with six components (exponent 13)

> **Theorem** (`div_rem`). For `x` and `y ≠ 0` in `R6` there are `q`, `r` with `x = q·y + r`
> and `|Nm r| < |Nm y|`.

So Euclid's algorithm runs on the six-component numbers of `Fermat/Thirteen/Six/Basic.lean`
exactly as on the integers, and every ideal is principal. The result itself is, as far as I
know, classical: in the usual language, the real subfield of the field of 13th roots of unity
is norm-Euclidean (recalled, not checked against a source). The proof below was derived from
scratch and uses whole numbers only: integers and `R6`; no real numbers, no number fields, no
polynomials.

## Why the proof for 7 does not carry over

With `n = Nm y` and `g = x · adj y` it is enough to find, for every `g` and every whole number
`m > 0`, a `k` with `Nm (g − m·k)² < m¹²` (`exists_small`; then `r = x − k·y`). For the triples
at 7 this followed from the trace form alone: every point is within `T < 3m²` of a multiple of
`m`, and the inequality of the means turns that into the bound for the norm. At 13 this fails:
the limit of the inequality of the means is `T < 6m²`, and there is a point at distance
`455/72 > 6` from the lattice (computed, entry 33 of the journal; not proved here).

**The idea**: the norm does not change when a number is multiplied by a unit `u`, but the trace
form does. So it is enough that for each point *some* unit `u` brings `u·g` within `T < 6m²` of
a multiple of `m`. A computation found that the 64 units of `CellUnits.lean` suffice.

## The certificate

The certificate was found by computation (`experiments/path_w_cells.c`, written out by
`tools/gen_six_division.py`); nothing of it is trusted. It is checked by the kernel of Lean
(`tab_ok`, `cells_ok`: about 70,000 evaluations of the function `cellOK` of `CellCheck.lean`),
and this file proves what the check means.

After scaling by `m`, the remainders `r` with `0 ≤ r.xᵢ ≤ m` form a cube. It is cut into cells
of side `1/8` (some of them into 64 cells of side `1/16`). For a cell with centre `n / den2`
and half-side `1 / den2` the certificate names a unit `u` and a whole point `q`; with
`W = u·n − den2·q` the check is

    T(W) + 2·Σₖ |B(W, u·eₖ)| + K_u < 6·den2²,

where `B` is the bilinear form of `T` and `K_u` bounds `T(±u·e₀ ± … ± u·e₅)` at the 64 choices
of signs.

## The proof

1. **A cell is settled by its check** (`T_lt_of_boundOK`, `leaf_small`). For `r` in the cell,
   `den2·(u·r − m·q) = m·W + u·ρ` with `|ρᵢ| ≤ m`. Expand `T` of the sum: the mixed term is at
   most `2m²·Σ|B(W, u·eₖ)|`, and `T(u·ρ) ≤ m²·K_u` because `ρ ↦ T(u·ρ)` is convex in each
   coordinate (`T_convex`), so on the cube `|ρᵢ| ≤ m` it is largest at a corner (`T_lin_box`).
   Hence `T(u·r − m·q) < 6m²`, so `Nm(u·r − m·q)² < m¹²` by the inequality of the means
   (`Nm_sq_lt`), and `r − m·(u⁻¹q) = u⁻¹·(u·r − m·q)` has the same norm up to sign.
2. **Reading the table** (`chk_spec`, `chk2_cell`, `subOK_bits`): the recursive check, once it
   has returned `true`, says that every cell with indices `j₀ ≥ j₁, …, j₅` passes.
3. **A point in normal position** (`small_of_normal`): `0 ≤ rᵢ ≤ r₀ ≤ m` and `Σ rᵢ ≤ 3m`. Its
   cell has `Σ jᵢ ≤ 24`, so it is not skipped; it is a leaf or one of its 64 halves is.
4. **Every point reduces to normal position** (`small_of_box`, `small_of_cube`,
   `exists_small`): reduce the components modulo `m`; if their sum exceeds `3m`, replace `r` by
   `m·(1, …, 1) − r` (the norm is even, `Nm (−x) = Nm x`); then rotate the largest component
   to the front (the conjugation is the cyclic shift and does not change the norm).
5. **Division** (`div_rem`), as for the triples; then Mathlib's `EuclideanDomain`, from which
   `IsPrincipalIdealRing R6` follows.
-/

-- keep `NoZeroDivisors ℤ` from being found through the norm on `ℤ` with values in `ℝ`
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat.Thirteen.Six

/-! ### Being close to a multiple of `m`, and what does not change it -/

/-- `g` differs from a multiple of the whole number `m` by a number of norm below `m⁶` (in
absolute value). -/
def Small (g : R6) (m : ℤ) : Prop := ∃ k : R6, Nm (g - (m : R6) * k) ^ 2 < m ^ 12

theorem small_add_mul {g : R6} {m : ℤ} (h : Small g m) (x : R6) : Small (g + (m : R6) * x) m := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + x, ?_⟩
  have e : g + (m : R6) * x - (m : R6) * (k + x) = g - (m : R6) * k := by ring
  rw [e]
  exact hk

/-- Adding a multiple of `m` changes nothing. -/
theorem small_add_mul_iff (g x : R6) (m : ℤ) : Small (g + (m : R6) * x) m ↔ Small g m := by
  refine ⟨fun h => ?_, fun h => small_add_mul h x⟩
  have h' := small_add_mul h (-x)
  have e : g + (m : R6) * x + (m : R6) * -x = g := by ring
  rwa [e] at h'

theorem small_neg {g : R6} {m : ℤ} (h : Small g m) : Small (-g) m := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  have e : -g - (m : R6) * -k = -(g - (m : R6) * k) := by ring
  rw [e, Nm_neg]
  exact hk

/-- Changing the sign changes nothing: the norm has even degree. -/
theorem small_neg_iff (g : R6) (m : ℤ) : Small (-g) m ↔ Small g m := by
  refine ⟨fun h => ?_, small_neg⟩
  have h' := small_neg h
  rwa [neg_neg] at h'

theorem small_sh {g : R6} {m : ℤ} (h : Small g m) : Small (sh g) m := by
  obtain ⟨k, hk⟩ := h
  refine ⟨sh k, ?_⟩
  have e : sh g - (m : R6) * sh k = sh (g - (m : R6) * k) := by
    rw [map_sub, map_mul, sh_intCast]
  rw [e, Nm_sh]
  exact hk

/-- The conjugation changes nothing: it fixes whole numbers and the norm. -/
theorem small_sh_iff (g : R6) (m : ℤ) : Small (sh g) m ↔ Small g m := by
  refine ⟨fun h => ?_, small_sh⟩
  have h' := small_sh (small_sh (small_sh (small_sh (small_sh h))))
  rwa [sh_six] at h'

theorem sh_mk (a b c d e f : ℤ) : sh ⟨a, b, c, d, e, f⟩ = ⟨f, a, b, c, d, e⟩ := rfl

/-! ### The trace form and its bilinear form -/

theorem Tq_eq_T (w : R6) : Tq w = T w := by
  simp only [Tq, T]
  ring

theorem T_add (x y : R6) : T (x + y) = T x + 2 * Bf x y + T y := by
  simp only [T, Bf, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5]
  ring

theorem Bf_intCast_mul (m : ℤ) (x y : R6) : Bf ((m : R6) * x) y = m * Bf x y := by
  simp only [Bf, intCast_mul_x0, intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4,
    intCast_mul_x5]
  ring

theorem Bf_lin (W : R6) (d : UnitData) (r0 r1 r2 r3 r4 r5 : ℤ) :
    Bf W (lin d r0 r1 r2 r3 r4 r5) = r0 * Bf W d.c0 + r1 * Bf W d.c1 + r2 * Bf W d.c2 +
      r3 * Bf W d.c3 + r4 * Bf W d.c4 + r5 * Bf W d.c5 := by
  simp only [Bf, lin]
  ring

/-- **The trace form is convex along every line**: between two points of the line it is at
most the larger of its values at the two points. (The defect is
`(t − l)(h − t)(h − l)·T c ≥ 0`.) -/
theorem T_convex (a c : R6) {l t h K : ℤ} (hl : l ≤ t) (hu : t ≤ h) (hlh : l < h)
    (h1 : T (a + (l : R6) * c) ≤ K) (h2 : T (a + (h : R6) * c) ≤ K) :
    T (a + (t : R6) * c) ≤ K := by
  have e : T (a + (t : R6) * c) * (h - l) =
      T (a + (l : R6) * c) * (h - t) + T (a + (h : R6) * c) * (t - l) -
        (t - l) * (h - t) * (h - l) * T c := by
    simp only [T, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, intCast_mul_x0,
      intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4, intCast_mul_x5]
    ring
  have p := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hu))
    (sub_nonneg.2 hlh.le)) (T_nonneg c)
  have q1 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hu)
  have q2 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hl)
  have q : T (a + (t : R6) * c) * (h - l) ≤ K * (h - l) := by linarith
  exact le_of_mul_le_mul_right q (sub_pos.2 hlh)

/-! ### The combinations `lin d` of the six columns of a unit -/

theorem lin_eq0 (d : UnitData) (s r1 r2 r3 r4 r5 : ℤ) :
    lin d s r1 r2 r3 r4 r5 = lin d 0 r1 r2 r3 r4 r5 + (s : R6) * d.c0 := by
  ext <;> simp only [lin, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, intCast_mul_x0,
    intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4, intCast_mul_x5] <;> ring

theorem lin_eq1 (d : UnitData) (r0 s r2 r3 r4 r5 : ℤ) :
    lin d r0 s r2 r3 r4 r5 = lin d r0 0 r2 r3 r4 r5 + (s : R6) * d.c1 := by
  ext <;> simp only [lin, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, intCast_mul_x0,
    intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4, intCast_mul_x5] <;> ring

theorem lin_eq2 (d : UnitData) (r0 r1 s r3 r4 r5 : ℤ) :
    lin d r0 r1 s r3 r4 r5 = lin d r0 r1 0 r3 r4 r5 + (s : R6) * d.c2 := by
  ext <;> simp only [lin, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, intCast_mul_x0,
    intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4, intCast_mul_x5] <;> ring

theorem lin_eq3 (d : UnitData) (r0 r1 r2 s r4 r5 : ℤ) :
    lin d r0 r1 r2 s r4 r5 = lin d r0 r1 r2 0 r4 r5 + (s : R6) * d.c3 := by
  ext <;> simp only [lin, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, intCast_mul_x0,
    intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4, intCast_mul_x5] <;> ring

theorem lin_eq4 (d : UnitData) (r0 r1 r2 r3 s r5 : ℤ) :
    lin d r0 r1 r2 r3 s r5 = lin d r0 r1 r2 r3 0 r5 + (s : R6) * d.c4 := by
  ext <;> simp only [lin, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, intCast_mul_x0,
    intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4, intCast_mul_x5] <;> ring

theorem lin_eq5 (d : UnitData) (r0 r1 r2 r3 r4 s : ℤ) :
    lin d r0 r1 r2 r3 r4 s = lin d r0 r1 r2 r3 r4 0 + (s : R6) * d.c5 := by
  ext <;> simp only [lin, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, intCast_mul_x0,
    intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4, intCast_mul_x5] <;> ring

theorem lin_mul (d : UnitData) (m s0 s1 s2 s3 s4 s5 : ℤ) :
    lin d (s0 * m) (s1 * m) (s2 * m) (s3 * m) (s4 * m) (s5 * m) =
      (m : R6) * lin d s0 s1 s2 s3 s4 s5 := by
  ext <;> simp only [lin, intCast_mul_x0, intCast_mul_x1, intCast_mul_x2, intCast_mul_x3,
    intCast_mul_x4, intCast_mul_x5] <;> ring

/-- If the columns of `d` are the products of `d.u` with the basis, then `lin d` is
multiplication by `d.u`. -/
theorem mul_eq_lin {d : UnitData} (h0 : d.c0 = d.u * e0) (h1 : d.c1 = d.u * e1)
    (h2 : d.c2 = d.u * e2) (h3 : d.c3 = d.u * e3) (h4 : d.c4 = d.u * e4) (h5 : d.c5 = d.u * e5)
    (x : R6) : d.u * x = lin d x.x0 x.x1 x.x2 x.x3 x.x4 x.x5 := by
  have e : d.u * x = (x.x0 : R6) * d.c0 + (x.x1 : R6) * d.c1 + (x.x2 : R6) * d.c2 +
      (x.x3 : R6) * d.c3 + (x.x4 : R6) * d.c4 + (x.x5 : R6) * d.c5 := by
    rw [h0, h1, h2, h3, h4, h5]
    conv_lhs => rw [eq_components x]
    ring
  rw [e]
  ext <;> simp only [lin, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, intCast_mul_x0,
    intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4, intCast_mul_x5]

/-- **On the cube `|ρᵢ| ≤ m` the form `T (lin d ρ)` is largest at a corner.** -/
theorem T_lin_box {d : UnitData} {K m : ℤ} (hm : 0 < m)
    (hc : ∀ s0 s1 s2 s3 s4 s5 : ℤ, (s0 = -1 ∨ s0 = 1) → (s1 = -1 ∨ s1 = 1) →
      (s2 = -1 ∨ s2 = 1) → (s3 = -1 ∨ s3 = 1) → (s4 = -1 ∨ s4 = 1) → (s5 = -1 ∨ s5 = 1) →
      T (lin d s0 s1 s2 s3 s4 s5) ≤ K)
    {r0 r1 r2 r3 r4 r5 : ℤ} (h0 : |r0| ≤ m) (h1 : |r1| ≤ m) (h2 : |r2| ≤ m) (h3 : |r3| ≤ m)
    (h4 : |r4| ≤ m) (h5 : |r5| ≤ m) : T (lin d r0 r1 r2 r3 r4 r5) ≤ m ^ 2 * K := by
  have hm2 : (0 : ℤ) ≤ m ^ 2 := by positivity
  have lt : -1 * m < 1 * m := by linarith
  obtain ⟨l0, u0⟩ := abs_le.mp h0
  obtain ⟨l1, u1⟩ := abs_le.mp h1
  obtain ⟨l2, u2⟩ := abs_le.mp h2
  obtain ⟨l3, u3⟩ := abs_le.mp h3
  obtain ⟨l4, u4⟩ := abs_le.mp h4
  obtain ⟨l5, u5⟩ := abs_le.mp h5
  -- the 64 corners
  have c0 : ∀ s0 s1 s2 s3 s4 s5 : ℤ, (s0 = -1 ∨ s0 = 1) → (s1 = -1 ∨ s1 = 1) →
      (s2 = -1 ∨ s2 = 1) → (s3 = -1 ∨ s3 = 1) → (s4 = -1 ∨ s4 = 1) → (s5 = -1 ∨ s5 = 1) →
      T (lin d (s0 * m) (s1 * m) (s2 * m) (s3 * m) (s4 * m) (s5 * m)) ≤ m ^ 2 * K := by
    intro s0 s1 s2 s3 s4 s5 e0 e1 e2 e3 e4 e5
    rw [lin_mul, T_intCast_mul]
    exact mul_le_mul_of_nonneg_left (hc s0 s1 s2 s3 s4 s5 e0 e1 e2 e3 e4 e5) hm2
  -- one coordinate after the other
  have c1 : ∀ s1 s2 s3 s4 s5 : ℤ, (s1 = -1 ∨ s1 = 1) → (s2 = -1 ∨ s2 = 1) →
      (s3 = -1 ∨ s3 = 1) → (s4 = -1 ∨ s4 = 1) → (s5 = -1 ∨ s5 = 1) →
      T (lin d r0 (s1 * m) (s2 * m) (s3 * m) (s4 * m) (s5 * m)) ≤ m ^ 2 * K := by
    intro s1 s2 s3 s4 s5 e1 e2 e3 e4 e5
    have a := c0 (-1) s1 s2 s3 s4 s5 (Or.inl rfl) e1 e2 e3 e4 e5
    have b := c0 1 s1 s2 s3 s4 s5 (Or.inr rfl) e1 e2 e3 e4 e5
    rw [lin_eq0] at a b ⊢
    exact T_convex _ _ (by linarith) (by linarith) lt a b
  have c2 : ∀ s2 s3 s4 s5 : ℤ, (s2 = -1 ∨ s2 = 1) → (s3 = -1 ∨ s3 = 1) →
      (s4 = -1 ∨ s4 = 1) → (s5 = -1 ∨ s5 = 1) →
      T (lin d r0 r1 (s2 * m) (s3 * m) (s4 * m) (s5 * m)) ≤ m ^ 2 * K := by
    intro s2 s3 s4 s5 e2 e3 e4 e5
    have a := c1 (-1) s2 s3 s4 s5 (Or.inl rfl) e2 e3 e4 e5
    have b := c1 1 s2 s3 s4 s5 (Or.inr rfl) e2 e3 e4 e5
    rw [lin_eq1] at a b ⊢
    exact T_convex _ _ (by linarith) (by linarith) lt a b
  have c3 : ∀ s3 s4 s5 : ℤ, (s3 = -1 ∨ s3 = 1) → (s4 = -1 ∨ s4 = 1) → (s5 = -1 ∨ s5 = 1) →
      T (lin d r0 r1 r2 (s3 * m) (s4 * m) (s5 * m)) ≤ m ^ 2 * K := by
    intro s3 s4 s5 e3 e4 e5
    have a := c2 (-1) s3 s4 s5 (Or.inl rfl) e3 e4 e5
    have b := c2 1 s3 s4 s5 (Or.inr rfl) e3 e4 e5
    rw [lin_eq2] at a b ⊢
    exact T_convex _ _ (by linarith) (by linarith) lt a b
  have c4 : ∀ s4 s5 : ℤ, (s4 = -1 ∨ s4 = 1) → (s5 = -1 ∨ s5 = 1) →
      T (lin d r0 r1 r2 r3 (s4 * m) (s5 * m)) ≤ m ^ 2 * K := by
    intro s4 s5 e4 e5
    have a := c3 (-1) s4 s5 (Or.inl rfl) e4 e5
    have b := c3 1 s4 s5 (Or.inr rfl) e4 e5
    rw [lin_eq3] at a b ⊢
    exact T_convex _ _ (by linarith) (by linarith) lt a b
  have c5 : ∀ s5 : ℤ, (s5 = -1 ∨ s5 = 1) → T (lin d r0 r1 r2 r3 r4 (s5 * m)) ≤ m ^ 2 * K := by
    intro s5 e5
    have a := c4 (-1) s5 (Or.inl rfl) e5
    have b := c4 1 s5 (Or.inr rfl) e5
    rw [lin_eq4] at a b ⊢
    exact T_convex _ _ (by linarith) (by linarith) lt a b
  have a := c5 (-1) (Or.inl rfl)
  have b := c5 1 (Or.inr rfl)
  rw [lin_eq5] at a b ⊢
  exact T_convex _ _ (by linarith) (by linarith) lt a b

/-! ### What the check of a unit means -/

theorem sign_bit {s : ℤ} (h : s = -1 ∨ s = 1) : ∃ b : ℕ, b < 2 ∧ s = 2 * (b : ℤ) - 1 := by
  rcases h with rfl | rfl
  · exact ⟨0, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩

/-- A unit of the table that passes `unitOK`: `u·u⁻¹ = 1`, the six columns are the products of
`u` with the basis, and `K` bounds the trace form at the 64 sums `±u·e₀ ± … ± u·e₅`. -/
theorem unitOK_spec {d : UnitData} (h : unitOK d = true) :
    d.u * d.uinv = 1 ∧ d.c0 = d.u * e0 ∧ d.c1 = d.u * e1 ∧ d.c2 = d.u * e2 ∧ d.c3 = d.u * e3 ∧
      d.c4 = d.u * e4 ∧ d.c5 = d.u * e5 ∧
      ∀ s0 s1 s2 s3 s4 s5 : ℤ, (s0 = -1 ∨ s0 = 1) → (s1 = -1 ∨ s1 = 1) → (s2 = -1 ∨ s2 = 1) →
        (s3 = -1 ∨ s3 = 1) → (s4 = -1 ∨ s4 = 1) → (s5 = -1 ∨ s5 = 1) →
        T (lin d s0 s1 s2 s3 s4 s5) ≤ d.K := by
  simp only [unitOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hu, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hK⟩ := h
  refine ⟨hu, h0, h1, h2, h3, h4, h5, ?_⟩
  intro s0 s1 s2 s3 s4 s5 e0 e1 e2 e3 e4 e5
  obtain ⟨b0, hb0, rfl⟩ := sign_bit e0
  obtain ⟨b1, hb1, rfl⟩ := sign_bit e1
  obtain ⟨b2, hb2, rfl⟩ := sign_bit e2
  obtain ⟨b3, hb3, rfl⟩ := sign_bit e3
  obtain ⟨b4, hb4, rfl⟩ := sign_bit e4
  obtain ⟨b5, hb5, rfl⟩ := sign_bit e5
  have h := hK (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) (by omega)
  have q0 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) % 2 = b0 := by omega
  have q1 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 2 % 2 = b1 := by omega
  have q2 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 4 % 2 = b2 := by omega
  have q3 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 8 % 2 = b3 := by omega
  have q4 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 16 % 2 = b4 := by omega
  have q5 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 32 % 2 = b5 := by omega
  rw [q0, q1, q2, q3, q4, q5, Tq_eq_T] at h
  exact h

/-! ### A cell is settled by its check -/

theorem mul_le_mul_natAbs {ρ m : ℤ} (h : |ρ| ≤ m) (B : ℤ) : ρ * B ≤ m * (B.natAbs : ℤ) := by
  rw [Int.natCast_natAbs]
  calc ρ * B ≤ |ρ * B| := le_abs_self _
    _ = |ρ| * |B| := abs_mul _ _
    _ ≤ m * |B| := mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- **The inequality of the check bounds the trace form on the whole cell.** If
`den2·E = m·W + lin d ρ` with `|ρᵢ| ≤ m`, and `W` passes `boundOK`, then `T E < 6m²`. -/
theorem T_lt_of_boundOK {d : UnitData} {den2 m : ℤ} (hden : 0 < den2) (hm : 0 < m)
    (hK : ∀ s0 s1 s2 s3 s4 s5 : ℤ, (s0 = -1 ∨ s0 = 1) → (s1 = -1 ∨ s1 = 1) →
      (s2 = -1 ∨ s2 = 1) → (s3 = -1 ∨ s3 = 1) → (s4 = -1 ∨ s4 = 1) → (s5 = -1 ∨ s5 = 1) →
      T (lin d s0 s1 s2 s3 s4 s5) ≤ d.K)
    {W E : R6} {ρ0 ρ1 ρ2 ρ3 ρ4 ρ5 : ℤ} (h0 : |ρ0| ≤ m) (h1 : |ρ1| ≤ m) (h2 : |ρ2| ≤ m)
    (h3 : |ρ3| ≤ m) (h4 : |ρ4| ≤ m) (h5 : |ρ5| ≤ m) (hb : boundOK d den2 W = true)
    (key : (den2 : R6) * E = (m : R6) * W + lin d ρ0 ρ1 ρ2 ρ3 ρ4 ρ5) : T E < 6 * m ^ 2 := by
  have hbox := T_lin_box hm hK h0 h1 h2 h3 h4 h5
  have hT : den2 ^ 2 * T E = m ^ 2 * T W + 2 * (m * Bf W (lin d ρ0 ρ1 ρ2 ρ3 ρ4 ρ5)) +
      T (lin d ρ0 ρ1 ρ2 ρ3 ρ4 ρ5) := by
    rw [← T_intCast_mul, key, T_add, T_intCast_mul, Bf_intCast_mul]
  rw [Bf_lin] at hT
  simp only [boundOK, decide_eq_true_eq, Tq_eq_T] at hb
  have b0 := mul_le_mul_natAbs h0 (Bf W d.c0)
  have b1 := mul_le_mul_natAbs h1 (Bf W d.c1)
  have b2 := mul_le_mul_natAbs h2 (Bf W d.c2)
  have b3 := mul_le_mul_natAbs h3 (Bf W d.c3)
  have b4 := mul_le_mul_natAbs h4 (Bf W d.c4)
  have b5 := mul_le_mul_natAbs h5 (Bf W d.c5)
  have hA : ρ0 * Bf W d.c0 + ρ1 * Bf W d.c1 + ρ2 * Bf W d.c2 + ρ3 * Bf W d.c3 +
      ρ4 * Bf W d.c4 + ρ5 * Bf W d.c5 ≤
      m * (((Bf W d.c0).natAbs : ℤ) + (Bf W d.c1).natAbs + (Bf W d.c2).natAbs +
        (Bf W d.c3).natAbs + (Bf W d.c4).natAbs + (Bf W d.c5).natAbs) := by
    linarith
  have hA' := mul_le_mul_of_nonneg_left hA hm.le
  have hm2 : (0 : ℤ) < m ^ 2 := by positivity
  have hd2 : (0 : ℤ) < den2 ^ 2 := by positivity
  have hb' := mul_lt_mul_of_pos_left hb hm2
  have hfin : den2 ^ 2 * T E < den2 ^ 2 * (6 * m ^ 2) := by linarith
  exact lt_of_mul_lt_mul_left hfin hd2.le

/-- **A cell is settled by its check.** Let `d` be a unit that passes `unitOK`, and let `r/m`
lie in the cell with centre `n / den2` and half-side `1 / den2`. If the code `k` passes
`boundOK`, then `d.u·r` is within `T < 6m²` of `m·q`, `q` the whole point of the code. -/
theorem leaf_T {d : UnitData} (hd : unitOK d = true) {den2 m : ℤ} (hden : 0 < den2)
    (hm : 0 < m) {n0 n1 n2 n3 n4 n5 : ℤ} {k : ℕ} {r : R6}
    (h0 : |den2 * r.x0 - n0 * m| ≤ m) (h1 : |den2 * r.x1 - n1 * m| ≤ m)
    (h2 : |den2 * r.x2 - n2 * m| ≤ m) (h3 : |den2 * r.x3 - n3 * m| ≤ m)
    (h4 : |den2 * r.x4 - n4 * m| ≤ m) (h5 : |den2 * r.x5 - n5 * m| ≤ m)
    (hb : boundOK d den2 (rem6 d den2 n0 n1 n2 n3 n4 n5 k) = true) :
    T (d.u * r - (m : R6) * quo6 d den2 n0 n1 n2 n3 n4 n5 k) < 6 * m ^ 2 := by
  obtain ⟨-, c0, c1, c2, c3, c4, c5, hK⟩ := unitOK_spec hd
  have key : (den2 : R6) * (d.u * r - (m : R6) * quo6 d den2 n0 n1 n2 n3 n4 n5 k) =
      (m : R6) * rem6 d den2 n0 n1 n2 n3 n4 n5 k +
        lin d (den2 * r.x0 - n0 * m) (den2 * r.x1 - n1 * m) (den2 * r.x2 - n2 * m)
          (den2 * r.x3 - n3 * m) (den2 * r.x4 - n4 * m) (den2 * r.x5 - n5 * m) := by
    rw [mul_eq_lin c0 c1 c2 c3 c4 c5 r]
    ext <;> simp only [rem6, lin, add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, sub_x0, sub_x1,
      sub_x2, sub_x3, sub_x4, sub_x5, intCast_mul_x0, intCast_mul_x1, intCast_mul_x2,
      intCast_mul_x3, intCast_mul_x4, intCast_mul_x5] <;> ring
  exact T_lt_of_boundOK hden hm hK h0 h1 h2 h3 h4 h5 hb key

/-- **A cell is settled by its check**: every point of the cell is `Small`. -/
theorem leaf_small {d : UnitData} (hd : unitOK d = true) {den2 m : ℤ} (hden : 0 < den2)
    (hm : 0 < m) {n0 n1 n2 n3 n4 n5 : ℤ} {k : ℕ} {r : R6}
    (h0 : |den2 * r.x0 - n0 * m| ≤ m) (h1 : |den2 * r.x1 - n1 * m| ≤ m)
    (h2 : |den2 * r.x2 - n2 * m| ≤ m) (h3 : |den2 * r.x3 - n3 * m| ≤ m)
    (h4 : |den2 * r.x4 - n4 * m| ≤ m) (h5 : |den2 * r.x5 - n5 * m| ≤ m)
    (hb : boundOK d den2 (rem6 d den2 n0 n1 n2 n3 n4 n5 k) = true) : Small r m := by
  have hN := Nm_sq_lt (leaf_T hd hden hm h0 h1 h2 h3 h4 h5 hb)
  obtain ⟨hu, -⟩ := unitOK_spec hd
  generalize quo6 d den2 n0 n1 n2 n3 n4 n5 k = q at hN
  refine ⟨d.uinv * q, ?_⟩
  have e : r - (m : R6) * (d.uinv * q) = d.uinv * (d.u * r - (m : R6) * q) := by
    calc r - (m : R6) * (d.uinv * q) = d.u * d.uinv * r - (m : R6) * (d.uinv * q) := by
          rw [hu, one_mul]
      _ = d.uinv * (d.u * r - (m : R6) * q) := by ring
  have hn : Nm d.uinv ^ 2 = 1 := by
    have h1 : Nm d.uinv * Nm d.u = 1 := by rw [← Nm_mul, mul_comm, hu, Nm_one]
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h1) with h | h <;> rw [h] <;> norm_num
  rw [e, Nm_mul, mul_pow, hn, one_mul]
  exact hN

/-! ### Reading the table -/

/-- The pattern of the recursive checks `chk5 … chk2`: a list is checked entry by entry, the
index running over `n, n + 2, …` up to `lim`. If the check returns `true`, every index below
`lim` has an entry that passes. -/
theorem chk_spec {α : Type} (P : ℤ → α → Bool) (lim : ℤ) (f : ℤ → List α → Bool)
    (hnil : ∀ n, f n [] = (n == lim)) (hcons : ∀ n c l, f n (c :: l) = (P n c && f (n + 2) l)) :
    ∀ (l : List α) (n : ℤ), f n l = true → ∀ i : ℕ, n + 2 * (i : ℤ) < lim →
      ∃ c, P (n + 2 * (i : ℤ)) c = true
  | [], n, h, i, hi => by
    rw [hnil, beq_iff_eq] at h
    omega
  | c :: l, n, h, i, hi => by
    rw [hcons, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have e : n + 2 * ((0 : ℕ) : ℤ) = n := by simp
      rw [e]
      exact ⟨c, h.1⟩
    | succ i =>
      obtain ⟨c', hc'⟩ := chk_spec P lim f hnil hcons l (n + 2) h.2 i (by push_cast at hi; omega)
      have e : n + 2 * ((i + 1 : ℕ) : ℤ) = n + 2 + 2 * (i : ℤ) := by push_cast; ring
      rw [e]
      exact ⟨c', hc'⟩

/-- A block that passes `chk2` has a cell that passes `cOK` for all indices below the limit. -/
theorem chk2_cell {tb : List UnitData} {lim n0 n1 : ℤ} {L : List (List (List (List Cell)))}
    (h : chk2 tb lim n0 n1 1 L = true) (i2 i3 i4 i5 : ℕ) (h2 : 1 + 2 * (i2 : ℤ) < lim)
    (h3 : 1 + 2 * (i3 : ℤ) < lim) (h4 : 1 + 2 * (i4 : ℤ) < lim) (h5 : 1 + 2 * (i5 : ℤ) < lim) :
    ∃ c, cOK tb n0 n1 (1 + 2 * (i2 : ℤ)) (1 + 2 * (i3 : ℤ)) (1 + 2 * (i4 : ℤ))
      (1 + 2 * (i5 : ℤ)) c = true := by
  obtain ⟨l3, k3⟩ := chk_spec (fun n c => chk3 tb lim n0 n1 n 1 c) lim (chk2 tb lim n0 n1)
    (fun _ => rfl) (fun _ _ _ => rfl) L 1 h i2 h2
  obtain ⟨l4, k4⟩ := chk_spec (fun n c => chk4 tb lim n0 n1 (1 + 2 * (i2 : ℤ)) n 1 c) lim
    (chk3 tb lim n0 n1 (1 + 2 * (i2 : ℤ))) (fun _ => rfl) (fun _ _ _ => rfl) l3 1 k3 i3 h3
  obtain ⟨l5, k5⟩ := chk_spec
    (fun n c => chk5 tb lim n0 n1 (1 + 2 * (i2 : ℤ)) (1 + 2 * (i3 : ℤ)) n 1 c) lim
    (chk4 tb lim n0 n1 (1 + 2 * (i2 : ℤ)) (1 + 2 * (i3 : ℤ))) (fun _ => rfl) (fun _ _ _ => rfl)
    l4 1 k4 i4 h4
  exact chk_spec
    (fun n c => cOK tb n0 n1 (1 + 2 * (i2 : ℤ)) (1 + 2 * (i3 : ℤ)) (1 + 2 * (i4 : ℤ)) n c) lim
    (chk5 tb lim n0 n1 (1 + 2 * (i2 : ℤ)) (1 + 2 * (i3 : ℤ)) (1 + 2 * (i4 : ℤ)))
    (fun _ => rfl) (fun _ _ _ => rfl) l5 1 k5 i5 h5

/-- The 64 halves of a cell: if `subOK` returns `true` from the half number `s` on, every half
number `t` from `s` to 63 has a code that passes. -/
theorem subOK_spec (tb : List UnitData) (n0 n1 n2 n3 n4 n5 : ℤ) :
    ∀ (l : List ℕ) (s : ℕ), subOK tb n0 n1 n2 n3 n4 n5 s l = true → ∀ t : ℕ, s ≤ t → t < 64 →
      ∃ c, cellOK tb 32 (2 * n0 - 1 + 2 * ((t % 2 : ℕ) : ℤ))
        (2 * n1 - 1 + 2 * ((t / 2 % 2 : ℕ) : ℤ)) (2 * n2 - 1 + 2 * ((t / 4 % 2 : ℕ) : ℤ))
        (2 * n3 - 1 + 2 * ((t / 8 % 2 : ℕ) : ℤ)) (2 * n4 - 1 + 2 * ((t / 16 % 2 : ℕ) : ℤ))
        (2 * n5 - 1 + 2 * ((t / 32 % 2 : ℕ) : ℤ)) c = true
  | [], s, h, t, h1, h2 => by
    simp only [subOK, beq_iff_eq] at h
    omega
  | c :: l, s, h, t, h1, h2 => by
    simp only [subOK, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h3
    · exact ⟨c, h.1⟩
    · exact subOK_spec tb n0 n1 n2 n3 n4 n5 l (s + 1) h.2 t h3 h2

/-- The half of a cell with given bits `b₀, …, b₅` has a code that passes. -/
theorem subOK_bits {tb : List UnitData} {n0 n1 n2 n3 n4 n5 : ℤ} {l : List ℕ}
    (h : subOK tb n0 n1 n2 n3 n4 n5 0 l = true) {b0 b1 b2 b3 b4 b5 : ℕ} (h0 : b0 < 2)
    (h1 : b1 < 2) (h2 : b2 < 2) (h3 : b3 < 2) (h4 : b4 < 2) (h5 : b5 < 2) :
    ∃ c, cellOK tb 32 (2 * n0 - 1 + 2 * (b0 : ℤ)) (2 * n1 - 1 + 2 * (b1 : ℤ))
      (2 * n2 - 1 + 2 * (b2 : ℤ)) (2 * n3 - 1 + 2 * (b3 : ℤ)) (2 * n4 - 1 + 2 * (b4 : ℤ))
      (2 * n5 - 1 + 2 * (b5 : ℤ)) c = true := by
  obtain ⟨c, hc⟩ := subOK_spec tb n0 n1 n2 n3 n4 n5 l 0 h
    (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) (Nat.zero_le _) (by omega)
  have q0 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) % 2 = b0 := by omega
  have q1 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 2 % 2 = b1 := by omega
  have q2 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 4 % 2 = b2 := by omega
  have q3 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 8 % 2 = b3 := by omega
  have q4 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 16 % 2 = b4 := by omega
  have q5 : (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 32 % 2 = b5 := by omega
  rw [q0, q1, q2, q3, q4, q5] at hc
  exact ⟨c, hc⟩

/-- A code that passes `cellOK` names a unit of the table, and the inequality holds for it. -/
theorem cellOK_spec {tb : List UnitData} {den2 n0 n1 n2 n3 n4 n5 : ℤ} {code : ℕ}
    (h : cellOK tb den2 n0 n1 n2 n3 n4 n5 code = true) :
    ∃ d ∈ tb, boundOK d den2 (rem6 d den2 n0 n1 n2 n3 n4 n5 (code / 128)) = true := by
  unfold cellOK at h
  split at h
  · exact absurd h (by decide)
  · next d hd => exact ⟨d, List.mem_of_getElem? hd, h⟩

/-! ### A point in normal position -/

/-- The index of the eighth of `[0, m]` that contains `x` (the last one for `x = m`). -/
def idx (m x : ℤ) : ℕ := min 7 (8 * x / m).toNat

theorem idx_le (m x : ℤ) : idx m x ≤ 7 := min_le_left _ _

theorem idx_mono {m : ℤ} (hm : 0 < m) {x y : ℤ} (h : x ≤ y) : idx m x ≤ idx m y := by
  have h1 := Int.ediv_le_ediv hm (show 8 * x ≤ 8 * y by linarith)
  unfold idx
  omega

theorem idx_spec {m x : ℤ} (hm : 0 < m) (h0 : 0 ≤ x) (h1 : x ≤ m) :
    (idx m x : ℤ) * m ≤ 8 * x ∧ 8 * x ≤ ((idx m x : ℤ) + 1) * m := by
  have a := Int.mul_ediv_self_le (x := 8 * x) hm.ne'
  have b := Int.lt_mul_ediv_self_add (x := 8 * x) hm
  have c : 0 ≤ 8 * x / m := Int.ediv_nonneg (by linarith) hm.le
  unfold idx
  generalize 8 * x / m = q at a b c
  rcases le_or_gt q 7 with h | h
  · have e : ((min 7 q.toNat : ℕ) : ℤ) = q := by omega
    rw [e]
    constructor <;> linarith
  · have e : ((min 7 q.toNat : ℕ) : ℤ) = 7 := by omega
    rw [e]
    have h8 : m * 8 ≤ m * q := mul_le_mul_of_nonneg_left (by omega) hm.le
    constructor <;> linarith

/-- A point of a cell of side `1/8` lies in one of its 64 halves. -/
theorem exists_bit {m x n : ℤ} (h : |16 * x - n * m| ≤ m) :
    ∃ b : ℕ, b < 2 ∧ |32 * x - (2 * n - 1 + 2 * (b : ℤ)) * m| ≤ m := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  by_cases c : n * m ≤ 16 * x
  · exact ⟨1, by decide, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · exact ⟨0, by decide, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩

/-- **A point in normal position is `Small`**: components between `0` and `m`, the first one
the largest, and sum at most `3m`. -/
theorem small_of_normal {m : ℤ} (hm : 0 < m) {a0 a1 a2 a3 a4 a5 : ℤ} (l1 : 0 ≤ a1)
    (l2 : 0 ≤ a2) (l3 : 0 ≤ a3) (l4 : 0 ≤ a4) (l5 : 0 ≤ a5) (u1 : a1 ≤ a0) (u2 : a2 ≤ a0)
    (u3 : a3 ≤ a0) (u4 : a4 ≤ a0) (u5 : a5 ≤ a0) (u0 : a0 ≤ m)
    (hs : a0 + a1 + a2 + a3 + a4 + a5 ≤ 3 * m) : Small ⟨a0, a1, a2, a3, a4, a5⟩ m := by
  have l0 : 0 ≤ a0 := l1.trans u1
  obtain ⟨p0, q0⟩ := idx_spec hm l0 u0
  obtain ⟨p1, q1⟩ := idx_spec hm l1 (u1.trans u0)
  obtain ⟨p2, q2⟩ := idx_spec hm l2 (u2.trans u0)
  obtain ⟨p3, q3⟩ := idx_spec hm l3 (u3.trans u0)
  obtain ⟨p4, q4⟩ := idx_spec hm l4 (u4.trans u0)
  obtain ⟨p5, q5⟩ := idx_spec hm l5 (u5.trans u0)
  have m1 := idx_mono hm u1
  have m2 := idx_mono hm u2
  have m3 := idx_mono hm u3
  have m4 := idx_mono hm u4
  have m5 := idx_mono hm u5
  have t0 := idx_le m a0
  generalize idx m a0 = j0 at p0 q0 m1 m2 m3 m4 m5 t0
  generalize idx m a1 = j1 at p1 q1 m1
  generalize idx m a2 = j2 at p2 q2 m2
  generalize idx m a3 = j3 at p3 q3 m3
  generalize idx m a4 = j4 at p4 q4 m4
  generalize idx m a5 = j5 at p5 q5 m5
  have hsum : j0 + j1 + j2 + j3 + j4 + j5 ≤ 24 := by
    have h1 : ((j0 + j1 + j2 + j3 + j4 + j5 : ℕ) : ℤ) * m ≤ 24 * m := by
      push_cast
      linarith
    have h2 := le_of_mul_le_mul_right h1 hm
    exact_mod_cast h2
  obtain ⟨c, hc⟩ := chk2_cell (cells_ok j0 j1 (by omega) (by omega)) j2 j3 j4 j5 (by omega)
    (by omega) (by omega) (by omega)
  have b0 : |16 * a0 - (2 * (j0 : ℤ) + 1) * m| ≤ m := abs_le.mpr ⟨by linarith, by linarith⟩
  have b1 : |16 * a1 - (2 * (j1 : ℤ) + 1) * m| ≤ m := abs_le.mpr ⟨by linarith, by linarith⟩
  have b2 : |16 * a2 - (1 + 2 * (j2 : ℤ)) * m| ≤ m := abs_le.mpr ⟨by linarith, by linarith⟩
  have b3 : |16 * a3 - (1 + 2 * (j3 : ℤ)) * m| ≤ m := abs_le.mpr ⟨by linarith, by linarith⟩
  have b4 : |16 * a4 - (1 + 2 * (j4 : ℤ)) * m| ≤ m := abs_le.mpr ⟨by linarith, by linarith⟩
  have b5 : |16 * a5 - (1 + 2 * (j5 : ℤ)) * m| ≤ m := abs_le.mpr ⟨by linarith, by linarith⟩
  cases c with
  | leaf code =>
    simp only [cOK] at hc
    obtain ⟨d, hd, hb⟩ := cellOK_spec hc
    exact leaf_small (List.all_eq_true.mp tab_ok d hd) (by norm_num) hm b0 b1 b2 b3 b4 b5 hb
  | split codes =>
    simp only [cOK] at hc
    obtain ⟨e0, f0, g0⟩ := exists_bit b0
    obtain ⟨e1, f1, g1⟩ := exists_bit b1
    obtain ⟨e2, f2, g2⟩ := exists_bit b2
    obtain ⟨e3, f3, g3⟩ := exists_bit b3
    obtain ⟨e4, f4, g4⟩ := exists_bit b4
    obtain ⟨e5, f5, g5⟩ := exists_bit b5
    obtain ⟨c', hc'⟩ := subOK_bits hc f0 f1 f2 f3 f4 f5
    obtain ⟨d, hd, hb⟩ := cellOK_spec hc'
    exact leaf_small (List.all_eq_true.mp tab_ok d hd) (by norm_num) hm g0 g1 g2 g3 g4 g5 hb
  | skip =>
    simp only [cOK, decide_eq_true_eq] at hc
    omega

/-! ### Every point reduces to normal position -/

/-- Components between `0` and `m` with sum at most `3m`: rotate the largest to the front. -/
theorem small_of_box {m : ℤ} (hm : 0 < m) {a0 a1 a2 a3 a4 a5 : ℤ} (l0 : 0 ≤ a0) (l1 : 0 ≤ a1)
    (l2 : 0 ≤ a2) (l3 : 0 ≤ a3) (l4 : 0 ≤ a4) (l5 : 0 ≤ a5) (u0 : a0 ≤ m) (u1 : a1 ≤ m)
    (u2 : a2 ≤ m) (u3 : a3 ≤ m) (u4 : a4 ≤ m) (u5 : a5 ≤ m)
    (hs : a0 + a1 + a2 + a3 + a4 + a5 ≤ 3 * m) : Small ⟨a0, a1, a2, a3, a4, a5⟩ m := by
  obtain ⟨M, hM, g0, g1, g2, g3, g4, g5⟩ : ∃ M : ℤ,
      (a0 = M ∨ a1 = M ∨ a2 = M ∨ a3 = M ∨ a4 = M ∨ a5 = M) ∧
        a0 ≤ M ∧ a1 ≤ M ∧ a2 ≤ M ∧ a3 ≤ M ∧ a4 ≤ M ∧ a5 ≤ M :=
    ⟨max a0 (max a1 (max a2 (max a3 (max a4 a5)))), by omega, by omega, by omega, by omega,
      by omega, by omega, by omega⟩
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_of_normal hm l1 l2 l3 l4 l5 g1 g2 g3 g4 g5 u0 hs
  · have h := small_sh (small_of_normal hm (a0 := a1) (a1 := a2) (a2 := a3) (a3 := a4)
      (a4 := a5) (a5 := a0) l2 l3 l4 l5 l0 g2 g3 g4 g5 g0 u1 (by linarith))
    simpa only [sh_mk] using h
  · have h := small_sh (small_sh (small_of_normal hm (a0 := a2) (a1 := a3) (a2 := a4)
      (a3 := a5) (a4 := a0) (a5 := a1) l3 l4 l5 l0 l1 g3 g4 g5 g0 g1 u2 (by linarith)))
    simpa only [sh_mk] using h
  · have h := small_sh (small_sh (small_sh (small_of_normal hm (a0 := a3) (a1 := a4)
      (a2 := a5) (a3 := a0) (a4 := a1) (a5 := a2) l4 l5 l0 l1 l2 g4 g5 g0 g1 g2 u3
      (by linarith))))
    simpa only [sh_mk] using h
  · have h := small_sh (small_sh (small_sh (small_sh (small_of_normal hm (a0 := a4)
      (a1 := a5) (a2 := a0) (a3 := a1) (a4 := a2) (a5 := a3) l5 l0 l1 l2 l3 g5 g0 g1 g2 g3 u4
      (by linarith)))))
    simpa only [sh_mk] using h
  · have h := small_sh (small_sh (small_sh (small_sh (small_sh (small_of_normal hm (a0 := a5)
      (a1 := a0) (a2 := a1) (a3 := a2) (a4 := a3) (a5 := a4) l0 l1 l2 l3 l4 g0 g1 g2 g3 g4 u5
      (by linarith))))))
    simpa only [sh_mk] using h

/-- Components between `0` and `m`: if the sum exceeds `3m`, pass to `m·(1, …, 1) − r`. -/
theorem small_of_cube {m : ℤ} (hm : 0 < m) {a0 a1 a2 a3 a4 a5 : ℤ} (l0 : 0 ≤ a0) (l1 : 0 ≤ a1)
    (l2 : 0 ≤ a2) (l3 : 0 ≤ a3) (l4 : 0 ≤ a4) (l5 : 0 ≤ a5) (u0 : a0 ≤ m) (u1 : a1 ≤ m)
    (u2 : a2 ≤ m) (u3 : a3 ≤ m) (u4 : a4 ≤ m) (u5 : a5 ≤ m) :
    Small ⟨a0, a1, a2, a3, a4, a5⟩ m := by
  by_cases hs : a0 + a1 + a2 + a3 + a4 + a5 ≤ 3 * m
  · exact small_of_box hm l0 l1 l2 l3 l4 l5 u0 u1 u2 u3 u4 u5 hs
  · have h := small_add_mul (small_neg (small_of_box hm (a0 := m - a0) (a1 := m - a1)
      (a2 := m - a2) (a3 := m - a3) (a4 := m - a4) (a5 := m - a5) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))) (-1)
    have e : -(⟨m - a0, m - a1, m - a2, m - a3, m - a4, m - a5⟩ : R6) + (m : R6) * (-1) =
        ⟨a0, a1, a2, a3, a4, a5⟩ := by
      ext <;> simp only [add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, neg_x0, neg_x1, neg_x2,
        neg_x3, neg_x4, neg_x5, intCast_mul_x0, intCast_mul_x1, intCast_mul_x2, intCast_mul_x3,
        intCast_mul_x4, intCast_mul_x5, one_x0, one_x1, one_x2, one_x3, one_x4, one_x5] <;> ring
    rwa [e] at h

/-- **Covering.** For every number `g` and every whole number `m > 0` there is a multiple of
`m` that differs from `g` by a number of norm below `m⁶` in absolute value. -/
theorem exists_small (g : R6) {m : ℤ} (hm : 0 < m) :
    ∃ k : R6, Nm (g - (m : R6) * k) ^ 2 < m ^ 12 := by
  have h : Small ⟨g.x0 % m, g.x1 % m, g.x2 % m, g.x3 % m, g.x4 % m, g.x5 % m⟩ m :=
    small_of_cube hm (Int.emod_nonneg _ hm.ne') (Int.emod_nonneg _ hm.ne')
      (Int.emod_nonneg _ hm.ne') (Int.emod_nonneg _ hm.ne') (Int.emod_nonneg _ hm.ne')
      (Int.emod_nonneg _ hm.ne') (Int.emod_lt_of_pos _ hm).le (Int.emod_lt_of_pos _ hm).le
      (Int.emod_lt_of_pos _ hm).le (Int.emod_lt_of_pos _ hm).le (Int.emod_lt_of_pos _ hm).le
      (Int.emod_lt_of_pos _ hm).le
  have h' := small_add_mul h ⟨g.x0 / m, g.x1 / m, g.x2 / m, g.x3 / m, g.x4 / m, g.x5 / m⟩
  have e : (⟨g.x0 % m, g.x1 % m, g.x2 % m, g.x3 % m, g.x4 % m, g.x5 % m⟩ : R6) +
      (m : R6) * ⟨g.x0 / m, g.x1 / m, g.x2 / m, g.x3 / m, g.x4 / m, g.x5 / m⟩ = g := by
    ext <;> simp only [add_x0, add_x1, add_x2, add_x3, add_x4, add_x5, intCast_mul_x0,
      intCast_mul_x1, intCast_mul_x2, intCast_mul_x3, intCast_mul_x4, intCast_mul_x5] <;>
      exact Int.emod_add_mul_ediv _ _
  rw [e] at h'
  exact h'

/-- Covering, for a whole number `n ≠ 0` of either sign. -/
theorem exists_small' (g : R6) {n : ℤ} (hn : n ≠ 0) :
    ∃ k : R6, Nm (g - (n : R6) * k) ^ 2 < n ^ 12 := by
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨k, hk⟩ := exists_small g (m := -n) (by linarith)
    refine ⟨-k, ?_⟩
    have e : g - (n : R6) * -k = g - ((-n : ℤ) : R6) * k := by
      rw [Int.cast_neg]
      ring
    rw [e]
    calc Nm (g - ((-n : ℤ) : R6) * k) ^ 2 < (-n) ^ 12 := hk
      _ = n ^ 12 := by ring
  · exact exists_small g h

/-! ### Division with remainder -/

/-- **Division with remainder**, with the squares of the norms. -/
theorem div_rem_sq (x : R6) {y : R6} (hy : y ≠ 0) :
    ∃ q r : R6, x = q * y + r ∧ Nm r ^ 2 < Nm y ^ 2 := by
  have hn : Nm y ≠ 0 := Nm_ne_zero hy
  obtain ⟨k, hk⟩ := exists_small' (x * adj y) hn
  refine ⟨k, x - k * y, by ring, ?_⟩
  have e1 : (x - k * y) * adj y = x * adj y - (Nm y : R6) * k := by
    rw [← mul_adj y]
    ring
  have e2 : Nm (x - k * y) * Nm y ^ 5 = Nm (x * adj y - (Nm y : R6) * k) := by
    rw [← e1, Nm_mul, Nm_adj]
  rw [← e2] at hk
  have h2 : Nm (x - k * y) ^ 2 * Nm y ^ 10 < Nm y ^ 2 * Nm y ^ 10 := by
    calc Nm (x - k * y) ^ 2 * Nm y ^ 10 = (Nm (x - k * y) * Nm y ^ 5) ^ 2 := by ring
      _ < Nm y ^ 12 := hk
      _ = Nm y ^ 2 * Nm y ^ 10 := by ring
  exact lt_of_mul_lt_mul_right h2 (by positivity)

/-- **Division with remainder.** -/
theorem div_rem (x : R6) {y : R6} (hy : y ≠ 0) :
    ∃ q r : R6, x = q * y + r ∧ (Nm r).natAbs < (Nm y).natAbs := by
  obtain ⟨q, r, h1, h2⟩ := div_rem_sq x hy
  exact ⟨q, r, h1, Int.natAbs_lt_iff_sq_lt.mpr h2⟩

/-- Division with remainder, with absolute values. -/
theorem div_rem_abs (x : R6) {y : R6} (hy : y ≠ 0) :
    ∃ q r : R6, x = q * y + r ∧ |Nm r| < |Nm y| := by
  obtain ⟨q, r, h1, h2⟩ := div_rem_sq x hy
  exact ⟨q, r, h1, sq_lt_sq.mp h2⟩

/-! ### As an instance of Mathlib's `EuclideanDomain` -/

open Classical in
/-- The quotient of a division with remainder (chosen; `0` when dividing by `0`). -/
noncomputable def quot (x y : R6) : R6 :=
  if h : y = 0 then 0 else (div_rem x h).choose

/-- The remainder of a division with remainder. -/
noncomputable def rem (x y : R6) : R6 := x - y * quot x y

theorem Nm_rem_lt (x : R6) {y : R6} (hy : y ≠ 0) : (Nm (rem x y)).natAbs < (Nm y).natAbs := by
  obtain ⟨r, h1, h2⟩ := (div_rem x hy).choose_spec
  have hq : quot x y = (div_rem x hy).choose := by simp [quot, hy]
  have e : rem x y = r := by
    rw [rem, hq]
    linear_combination h1
  rw [e]
  exact h2

noncomputable instance : EuclideanDomain R6 where
  quotient := quot
  quotient_zero x := by simp [quot]
  remainder := rem
  quotient_mul_add_remainder_eq x y := by rw [rem]; ring
  r x y := (Nm x).natAbs < (Nm y).natAbs
  r_wellFounded := InvImage.wf (fun x : R6 => (Nm x).natAbs) Nat.lt_wfRel.wf
  remainder_lt x {y} hy := Nm_rem_lt x hy
  mul_left_not_lt x {y} hy := by
    have h1 : 0 < (Nm y).natAbs := Int.natAbs_pos.mpr (Nm_ne_zero hy)
    rw [Nm_mul, Int.natAbs_mul, not_lt]
    exact Nat.le_mul_of_pos_right _ h1

/-- Every ideal of these numbers is principal. -/
instance : IsPrincipalIdealRing R6 := EuclideanDomain.instIsPrincipalIdealRing

/-- Hence factorisation into primes is unique. -/
example : UniqueFactorizationMonoid R6 := inferInstance

end Fermat.Thirteen.Six

#print axioms Fermat.Thirteen.Six.exists_small
#print axioms Fermat.Thirteen.Six.div_rem
#print axioms Fermat.Thirteen.Six.instEuclideanDomainR6
