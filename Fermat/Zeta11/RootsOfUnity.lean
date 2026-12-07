import Fermat.Zeta11.KnownUnits
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.IntervalCases

/-!
# Numbers of absolute value one, and units up to a power of `ζ`

Two statements about the ten-component numbers `a₀ + a₁ζ + … + a₉ζ⁹`.

> **U1** (`Z11.eq_zeta_pow_of_mul_conj`). If `ω · conj ω = 1`, then `ω` is one of the 22 numbers
> `±ζᵏ`, `k < 11`.

> **U2** (`Z11.exists_real_of_unit`). Every unit is a power of `ζ` times a unit equal to its own
> conjugate (a *real* unit).

Both are classical. U2 is Kummer's lemma on units (1840s). U1 is what its usual proof takes from
Kronecker's theorem (1857) on algebraic integers all of whose conjugates lie on the unit circle.
Here U1 is a count on a sum of squares, with whole numbers only.

## The route

1. If `ω · conj ω = 1` then the trace form of `ω` is `tr 1 = 10`. The trace form is
   `11·(a₀² + … + a₉²) − (a₀ + … + a₉)²`, which is the sum of the squares of the 55 differences
   of the eleven numbers `a₀, …, a₉, 0`.
2. That sum being 10 forces every `aᵢ` into `{−1, 0, 1}` (`sq_le_one_of_form`): twice the sum
   is at least `11·aᵢ²`, so `aᵢ² ≤ 1`.
3. So `S = Σ aᵢ²` counts the nonzero components and `s = Σ aᵢ` satisfies `|s| ≤ S ≤ 10` and
   `11·S − s² = 10`. The only solutions are `S = 1, s = ±1` and `S = 10, s = ±10`
   (`count_aux`): one component is `±1` and the rest are 0, or all ten are equal to `±1`.
   The first is `±ζᵏ` with `k ≤ 9`; the second is `∓ζ¹⁰`, because `1 + ζ + … + ζ¹⁰ = 0`
   (`eq_zeta_pow_of_Tr`).
4. For a unit `u` the number `u / conj u` has absolute value one, so `u = ±ζʲ·conj u`. The sign
   is `+`: otherwise `λ = 1 − ζ` would divide `2u`, since `u ≡ conj u` and `ζʲ ≡ 1` modulo `λ`,
   and `λ` divides neither 2 nor a unit. Then `ζ^(5j)·u` is equal to its conjugate, and
   `u = ζ^(6j)·(ζ^(5j)·u)`.
-/

namespace Fermat.Zeta11

namespace Z11

/-! ### Whole numbers: the count on the sum of squares -/
/-- If the form `11·Σ x² − (Σ x)²` of ten integers is 10, the first of them is `−1`, `0` or `1`.
The form is the sum of the squares of the differences of the ten numbers and `0`; twice it is
`11·a² + Σ (a − 2bⱼ)² + 2·Σ (bⱼ − bₖ)²`. (The form is symmetric, so the same holds for each of
the ten.) -/
theorem sq_le_one_of_form (a b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℤ)
    (h : 11 * (a ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2 + b7 ^ 2 + b8 ^ 2
          + b9 ^ 2) - (a + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9) ^ 2 = 10) :
    a ^ 2 ≤ 1 := by
  linarith [sq_nonneg (a - 2 * b1), sq_nonneg (a - 2 * b2), sq_nonneg (a - 2 * b3),
    sq_nonneg (a - 2 * b4), sq_nonneg (a - 2 * b5), sq_nonneg (a - 2 * b6), sq_nonneg (a - 2 * b7),
    sq_nonneg (a - 2 * b8), sq_nonneg (a - 2 * b9), sq_nonneg (b1 - b2), sq_nonneg (b1 - b3),
    sq_nonneg (b1 - b4), sq_nonneg (b1 - b5), sq_nonneg (b1 - b6), sq_nonneg (b1 - b7),
    sq_nonneg (b1 - b8), sq_nonneg (b1 - b9), sq_nonneg (b2 - b3), sq_nonneg (b2 - b4),
    sq_nonneg (b2 - b5), sq_nonneg (b2 - b6), sq_nonneg (b2 - b7), sq_nonneg (b2 - b8),
    sq_nonneg (b2 - b9), sq_nonneg (b3 - b4), sq_nonneg (b3 - b5), sq_nonneg (b3 - b6),
    sq_nonneg (b3 - b7), sq_nonneg (b3 - b8), sq_nonneg (b3 - b9), sq_nonneg (b4 - b5),
    sq_nonneg (b4 - b6), sq_nonneg (b4 - b7), sq_nonneg (b4 - b8), sq_nonneg (b4 - b9),
    sq_nonneg (b5 - b6), sq_nonneg (b5 - b7), sq_nonneg (b5 - b8), sq_nonneg (b5 - b9),
    sq_nonneg (b6 - b7), sq_nonneg (b6 - b8), sq_nonneg (b6 - b9), sq_nonneg (b7 - b8),
    sq_nonneg (b7 - b9), sq_nonneg (b8 - b9)]

/-- With `S` the number of nonzero components and `s` their sum: `11·S − s² = 10` and
`0 ≤ s ≤ S ≤ 10` leave only `S = s = 1` and `S = s = 10`. -/
theorem count_aux (S s : ℤ) (h : 11 * S - s ^ 2 = 10) (h0 : 0 ≤ s) (h1 : s ≤ S) (h2 : S ≤ 10) :
    (S = 1 ∧ s = 1) ∨ (S = 10 ∧ s = 10) := by
  have h3 : s ≤ 10 := le_trans h1 h2
  interval_cases s <;> omega

/-! ### Numbers of trace form 10 -/

theorem neg_ζ_pow_ten : -ζ ^ 10 = ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩ := by decide +kernel

theorem Tr_neg (x : Z11) : Tr (-x) = Tr x := by
  simp only [Tr, neg_a0, neg_a1, neg_a2, neg_a3, neg_a4, neg_a5, neg_a6, neg_a7, neg_a8, neg_a9]
  ring

/-- Ten integers, none negative, with sum 1: one of them is 1 and the others are 0, so they are
the components of `ζᵏ` for some `k ≤ 9`. -/
theorem eq_zeta_pow_of_nonneg_of_ev {x : Z11} (h0 : 0 ≤ x.a0) (h1 : 0 ≤ x.a1) (h2 : 0 ≤ x.a2)
    (h3 : 0 ≤ x.a3) (h4 : 0 ≤ x.a4) (h5 : 0 ≤ x.a5) (h6 : 0 ≤ x.a6) (h7 : 0 ≤ x.a7)
    (h8 : 0 ≤ x.a8) (h9 : 0 ≤ x.a9) (hs : ev x = 1) : ∃ k : ℕ, k < 10 ∧ x = ζ ^ k := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := x
  simp only [ev] at hs
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h : a0 = 1 ∨ a1 = 1 ∨ a2 = 1 ∨ a3 = 1 ∨ a4 = 1 ∨ a5 = 1 ∨ a6 = 1 ∨ a7 = 1 ∨ a8 = 1 ∨
      a9 = 1 := by
    omega
  rcases h with h | h | h | h | h | h | h | h | h | h
  · refine ⟨0, by norm_num, ?_⟩
    rw [pow_zero]
    ext <;>
      dsimp only [one_a0, one_a1, one_a2, one_a3, one_a4, one_a5, one_a6, one_a7, one_a8,
        one_a9] <;> omega
  · refine ⟨1, by norm_num, ?_⟩
    rw [pow_one]
    ext <;> dsimp only [ζ] <;> omega
  · refine ⟨2, by norm_num, ?_⟩
    rw [ζ_pow_2]
    ext <;> dsimp only <;> omega
  · refine ⟨3, by norm_num, ?_⟩
    rw [ζ_pow_3]
    ext <;> dsimp only <;> omega
  · refine ⟨4, by norm_num, ?_⟩
    rw [ζ_pow_4]
    ext <;> dsimp only <;> omega
  · refine ⟨5, by norm_num, ?_⟩
    rw [ζ_pow_5]
    ext <;> dsimp only <;> omega
  · refine ⟨6, by norm_num, ?_⟩
    rw [ζ_pow_6]
    ext <;> dsimp only <;> omega
  · refine ⟨7, by norm_num, ?_⟩
    rw [ζ_pow_7]
    ext <;> dsimp only <;> omega
  · refine ⟨8, by norm_num, ?_⟩
    rw [ζ_pow_8]
    ext <;> dsimp only <;> omega
  · refine ⟨9, by norm_num, ?_⟩
    rw [ζ_pow_9]
    ext <;> dsimp only <;> omega

/-- A number of trace form 10 whose components have a nonnegative sum is `ζᵏ` with `k ≤ 9`
(one component 1, the others 0) or `−ζ¹⁰` (all components 1). -/
theorem eq_zeta_pow_of_Tr_of_ev_nonneg {x : Z11} (hT : Tr x = 10) (hs : 0 ≤ ev x) :
    (∃ k : ℕ, k < 10 ∧ x = ζ ^ k) ∨ x = -ζ ^ 10 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := x
  simp only [Tr] at hT
  simp only [ev] at hs
  -- every component is `−1`, `0` or `1`
  have q0 : a0 ^ 2 ≤ 1 := sq_le_one_of_form a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hT
  have q1 : a1 ^ 2 ≤ 1 := sq_le_one_of_form a1 a0 a2 a3 a4 a5 a6 a7 a8 a9 (by rw [← hT]; ring)
  have q2 : a2 ^ 2 ≤ 1 := sq_le_one_of_form a2 a0 a1 a3 a4 a5 a6 a7 a8 a9 (by rw [← hT]; ring)
  have q3 : a3 ^ 2 ≤ 1 := sq_le_one_of_form a3 a0 a1 a2 a4 a5 a6 a7 a8 a9 (by rw [← hT]; ring)
  have q4 : a4 ^ 2 ≤ 1 := sq_le_one_of_form a4 a0 a1 a2 a3 a5 a6 a7 a8 a9 (by rw [← hT]; ring)
  have q5 : a5 ^ 2 ≤ 1 := sq_le_one_of_form a5 a0 a1 a2 a3 a4 a6 a7 a8 a9 (by rw [← hT]; ring)
  have q6 : a6 ^ 2 ≤ 1 := sq_le_one_of_form a6 a0 a1 a2 a3 a4 a5 a7 a8 a9 (by rw [← hT]; ring)
  have q7 : a7 ^ 2 ≤ 1 := sq_le_one_of_form a7 a0 a1 a2 a3 a4 a5 a6 a8 a9 (by rw [← hT]; ring)
  have q8 : a8 ^ 2 ≤ 1 := sq_le_one_of_form a8 a0 a1 a2 a3 a4 a5 a6 a7 a9 (by rw [← hT]; ring)
  have q9 : a9 ^ 2 ≤ 1 := sq_le_one_of_form a9 a0 a1 a2 a3 a4 a5 a6 a7 a8 (by rw [← hT]; ring)
  have l0 := Int.le_self_sq a0
  have l1 := Int.le_self_sq a1
  have l2 := Int.le_self_sq a2
  have l3 := Int.le_self_sq a3
  have l4 := Int.le_self_sq a4
  have l5 := Int.le_self_sq a5
  have l6 := Int.le_self_sq a6
  have l7 := Int.le_self_sq a7
  have l8 := Int.le_self_sq a8
  have l9 := Int.le_self_sq a9
  -- count the nonzero ones
  obtain ⟨hS, hs1⟩ | ⟨hS, hs1⟩ :=
    count_aux (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 +
        a5 ^ 2 + a6 ^ 2 + a7 ^ 2 + a8 ^ 2 + a9 ^ 2)
      (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) hT hs (by linarith) (by linarith)
  · -- one nonzero component, equal to 1
    exact Or.inl <| eq_zeta_pow_of_nonneg_of_ev
      (show 0 ≤ a0 by linarith [sq_nonneg a0])
      (show 0 ≤ a1 by linarith [sq_nonneg a1])
      (show 0 ≤ a2 by linarith [sq_nonneg a2])
      (show 0 ≤ a3 by linarith [sq_nonneg a3])
      (show 0 ≤ a4 by linarith [sq_nonneg a4])
      (show 0 ≤ a5 by linarith [sq_nonneg a5])
      (show 0 ≤ a6 by linarith [sq_nonneg a6])
      (show 0 ≤ a7 by linarith [sq_nonneg a7])
      (show 0 ≤ a8 by linarith [sq_nonneg a8])
      (show 0 ≤ a9 by linarith [sq_nonneg a9])
      hs1
  · -- all ten components equal to 1
    right
    rw [neg_ζ_pow_ten]
    ext <;> dsimp only <;> linarith

/-- **A number of trace form 10 is one of the 22 numbers `±ζᵏ`.** -/
theorem eq_zeta_pow_of_Tr {x : Z11} (hT : Tr x = 10) :
    ∃ k : ℕ, k < 11 ∧ (x = ζ ^ k ∨ x = -ζ ^ k) := by
  rcases le_total 0 (ev x) with hs | hs
  · rcases eq_zeta_pow_of_Tr_of_ev_nonneg hT hs with ⟨k, hk, h⟩ | h
    · exact ⟨k, by omega, Or.inl h⟩
    · exact ⟨10, by norm_num, Or.inr h⟩
  · have hT' : Tr (-x) = 10 := by rw [Tr_neg, hT]
    have hs' : 0 ≤ ev (-x) := by rw [ev_neg]; omega
    rcases eq_zeta_pow_of_Tr_of_ev_nonneg hT' hs' with ⟨k, hk, h⟩ | h
    · exact ⟨k, by omega, Or.inr (neg_eq_iff_eq_neg.mp h)⟩
    · exact ⟨10, by norm_num, Or.inl (neg_inj.mp h)⟩

/-- **U1. A number of absolute value one is a root of unity up to sign.** -/
theorem eq_zeta_pow_of_mul_conj {ω : Z11} (h : ω * conj ω = 1) :
    ∃ k : ℕ, k < 11 ∧ (ω = ζ ^ k ∨ ω = -ζ ^ k) :=
  eq_zeta_pow_of_Tr (by rw [← tr_mul_conj, h]; decide)

/-! ### A unit is a power of `ζ` times a real unit -/

/-- A number and its conjugate are congruent modulo `λ`. -/
theorem lam_dvd_conj_sub (x : Z11) : lam ∣ conj x - x := by
  rw [lam_dvd_iff, ev_sub, ev_conj]
  exact ⟨-x.a1, by ring⟩

/-- Every power of `ζ` is congruent to 1 modulo `λ`. -/
theorem lam_dvd_ζ_pow_sub_one (k : ℕ) : lam ∣ ζ ^ k - 1 := by
  have h : ζ - 1 ∣ ζ ^ k - 1 ^ k := sub_dvd_pow_sub_pow ζ 1 k
  rw [one_pow] at h
  exact dvd_trans ⟨-1, by decide +kernel⟩ h

theorem not_lam_dvd_two : ¬ lam ∣ (2 : Z11) := by
  rw [lam_dvd_iff]
  decide

/-- If `x = −ζᵏ·conj x`, then `λ ∣ x`. -/
theorem lam_dvd_of_eq_neg {x : Z11} {k : ℕ} (h : x = -ζ ^ k * conj x) : lam ∣ x := by
  have h2 : lam ∣ 2 * x := by
    have e : 2 * x = -(conj x - x) - (ζ ^ k - 1) * conj x := by linear_combination h
    rw [e]
    exact dvd_sub (dvd_neg.mpr (lam_dvd_conj_sub x))
      (Dvd.dvd.mul_right (lam_dvd_ζ_pow_sub_one k) _)
  exact (prime_lam.dvd_or_dvd h2).resolve_left not_lam_dvd_two

theorem zetaU_pow_eleven : zetaU ^ 11 = 1 := Units.ext ζ_pow_eleven

/-- **U2. Every unit is a power of `ζ` times a real unit.** -/
theorem exists_real_of_unit (u : Z11ˣ) :
    ∃ (k : ℕ) (r : Z11ˣ), k < 11 ∧ conj (r : Z11) = r ∧ u = zetaU ^ k * r := by
  have huv : (u : Z11) * ((u⁻¹ : Z11ˣ) : Z11) = 1 := u.mul_inv
  have hc : conj (u : Z11) * conj ((u⁻¹ : Z11ˣ) : Z11) = 1 := by rw [← map_mul, huv, map_one]
  -- `ω = u / conj u` has absolute value one
  have h1 : ((u : Z11) * conj ((u⁻¹ : Z11ˣ) : Z11)) *
      conj ((u : Z11) * conj ((u⁻¹ : Z11ˣ) : Z11)) = 1 := by
    rw [map_mul, conj_conj]
    linear_combination conj (u : Z11) * conj ((u⁻¹ : Z11ˣ) : Z11) * huv + hc
  obtain ⟨j, -, hw⟩ := eq_zeta_pow_of_mul_conj h1
  have h2 : (u : Z11) * conj ((u⁻¹ : Z11ˣ) : Z11) * conj (u : Z11) = u := by
    linear_combination (u : Z11) * hc
  rcases hw with hw | hw
  · -- `u = ζʲ·conj u`: then `ζ^(5j)·u` is real
    have h3 : (u : Z11) = ζ ^ j * conj (u : Z11) := by rw [← hw]; exact h2.symm
    have hz : (ζ ^ 10) ^ (5 * j) = ζ ^ (5 * j) * ζ ^ j := by
      rw [← pow_mul, ← pow_add, show 10 * (5 * j) = 11 * (4 * j) + (5 * j + j) by ring, pow_add,
        pow_mul, ζ_pow_eleven, one_pow, one_mul]
    obtain ⟨q, hq⟩ : ∃ q, 6 * j % 11 + 5 * j = 11 * q :=
      ⟨(6 * j % 11 + 5 * j) / 11, by omega⟩
    refine ⟨6 * j % 11, zetaU ^ (5 * j) * u, Nat.mod_lt _ (by norm_num), ?_, ?_⟩
    · rw [Units.val_mul, Units.val_pow_eq_pow_val, zetaU_val, map_mul, map_pow, conj_ζ, hz]
      linear_combination (-ζ ^ (5 * j)) * h3
    · rw [← mul_assoc, ← pow_add, hq, pow_mul, zetaU_pow_eleven, one_pow, one_mul]
  · -- `u = −ζʲ·conj u` is impossible: `λ` would divide the unit `u`
    exfalso
    have h3 : (u : Z11) = -ζ ^ j * conj (u : Z11) := by rw [← hw]; exact h2.symm
    exact not_lam_dvd_of_isUnit u.isUnit (lam_dvd_of_eq_neg h3)

end Z11

end Fermat.Zeta11

#print axioms Fermat.Zeta11.Z11.eq_zeta_pow_of_mul_conj
#print axioms Fermat.Zeta11.Z11.exists_real_of_unit
