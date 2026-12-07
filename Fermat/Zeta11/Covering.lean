import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Eleven integers that cannot be brought closer together

For eleven integers `d 0, …, d 10` put `Q d = Σ_{i<j} (d i − d j)²`, here written as
`11·Σ d i² − (Σ d i)²`. Suppose `n > 0` and no choice of a set `S` of coordinates makes `Q`
smaller when `n` is subtracted on `S`. Then

* `Q_le`: `Q d ≤ 10·n²`;
* `eq_case`: if `Q d = 10·n²`, the centred coordinates `11·d i − Σ d` are
  `n·(−5), n·(−4), …, n·5` in some order.

This is classical: it is the covering radius of the lattice A₁₀* together with its extreme
points (the deep holes). It is proved here with whole numbers only, by sorting and two summations
by parts.

## The proof

Write `c i = 11·d i − Σ d` (`centred`). Then `Σ c i = 0` and `Σ c i² = 11·Q d`, and for a set `S`
with `k` elements

  `Q (shift d n S) − Q d = n²·k·(11 − k) − 2n·Σ_{i ∈ S} c i`   (`Q_shift`),

so the hypothesis says `2·Σ_{i ∈ S} c i ≤ n·k·(11 − k)` for every `S` (`subset_bound`).

List the `c i` in ascending order, `e₀ ≤ e₁ ≤ … ≤ e₁₀`, and let `T_k` be the sum of the `k`
largest; `S` = their positions gives `2·T_k ≤ n·k·(11 − k) = 2·B_k`. With `T₀ = T₁₁ = 0`,

  `2·(110·n² − Σ e²) = Σ_{k=1}^{10} (2B_k − 2T_k)·(e_{11−k} − e_{10−k})`
  `                     + n·Σ_{k=1}^{10} (2B_k − 2T_k)`,

which is the two summations by parts in one identity, and every term on the right is `≥ 0`
(`sorted_eleven`). If the left side is zero then every `T_k = B_k`, so the `k`-th largest is
`B_k − B_{k−1} = n·(6 − k)`. The sorting permutation, inverted, is the `σ` of `eq_case`.
-/

namespace Fermat.Zeta11.Covering

open Finset

/-- `Σ_{i<j} (d i − d j)²`, written without pairs. -/
def Q (d : Fin 11 → ℤ) : ℤ := 11 * ∑ i, d i ^ 2 - (∑ i, d i) ^ 2

/-- Subtract `n` on the coordinates in `S`. -/
def shift (d : Fin 11 → ℤ) (n : ℤ) (S : Finset (Fin 11)) : Fin 11 → ℤ :=
  fun i => d i - if i ∈ S then n else 0

/-- The centred coordinates `11·d i − Σ d`. -/
def centred (d : Fin 11 → ℤ) : Fin 11 → ℤ := fun i => 11 * d i - ∑ j, d j

/-- The centred coordinates sum to zero. -/
theorem sum_centred (d : Fin 11 → ℤ) : ∑ i, centred d i = 0 := by
  simp [centred, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The squares of the centred coordinates sum to `11·Q d`. -/
theorem sum_centred_sq (d : Fin 11 → ℤ) : ∑ i, centred d i ^ 2 = 11 * Q d := by
  have h : ∀ i, centred d i ^ 2
      = 121 * d i ^ 2 - 22 * (∑ j, d j) * d i + (∑ j, d j) ^ 2 := fun i => by
    simp only [centred]; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Q]
  simp only [sum_const, card_univ, Fintype.card_fin, Int.nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The change in `Q` when `n` is subtracted on the `k` coordinates in `S`:
`n²·k·(11 − k) − 2n·Σ_{i ∈ S} c i`. -/
theorem Q_shift (d : Fin 11 → ℤ) (n : ℤ) (S : Finset (Fin 11)) :
    Q (shift d n S) - Q d
      = n ^ 2 * (S.card * (11 - S.card)) - 2 * n * ∑ i ∈ S, centred d i := by
  have h1 : ∑ i, (if i ∈ S then n else 0) = S.card * n := by simp
  have h2 : ∑ i, d i * (if i ∈ S then n else 0) = n * ∑ i ∈ S, d i := by
    simp [Finset.mul_sum, mul_comm]
  have h3 : ∑ i, (if i ∈ S then n else 0) ^ 2 = S.card * n ^ 2 := by
    simp [ite_pow]
  have h4 : ∑ i ∈ S, centred d i = 11 * ∑ i ∈ S, d i - S.card * ∑ j, d j := by
    simp [centred, Finset.sum_sub_distrib, Finset.mul_sum]
  have e1 : ∑ i, shift d n S i = ∑ i, d i - S.card * n := by
    simp [shift, Finset.sum_sub_distrib]
  have e2 : ∑ i, shift d n S i ^ 2
      = ∑ i, d i ^ 2 - 2 * (n * ∑ i ∈ S, d i) + S.card * n ^ 2 := by
    rw [← h2, ← h3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [shift]; ring
  unfold Q
  rw [e1, e2, h4]; ring

/-- What the hypothesis says about one set `S` with `k` elements:
`2·Σ_{i ∈ S} c i ≤ n·k·(11 − k)`. -/
theorem subset_bound (d : Fin 11 → ℤ) (n : ℤ) (hn : 0 < n)
    (hmin : ∀ S : Finset (Fin 11), Q d ≤ Q (shift d n S)) (S : Finset (Fin 11)) :
    2 * ∑ i ∈ S, centred d i ≤ n * (S.card * (11 - S.card)) := by
  have h := Q_shift d n S
  have h' := hmin S
  refine le_of_mul_le_mul_left ?_ hn
  nlinarith

/-- The statement for eleven integers already in ascending order: if they sum to zero and the
sum of the `k` largest is at most `n·k·(11 − k)/2` for `k = 1, …, 10`, then the sum of their
squares is at most `110·n²`, with equality only for `−5n, −4n, …, 5n`. -/
theorem sorted_eleven (n e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℤ) (hn : 0 < n)
    (m0 : e0 ≤ e1) (m1 : e1 ≤ e2) (m2 : e2 ≤ e3) (m3 : e3 ≤ e4) (m4 : e4 ≤ e5)
    (m5 : e5 ≤ e6) (m6 : e6 ≤ e7) (m7 : e7 ≤ e8) (m8 : e8 ≤ e9) (m9 : e9 ≤ e10)
    (hsum : e0 + e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10 = 0)
    (t1 : 2 * e10 ≤ n * 10)
    (t2 : 2 * (e9 + e10) ≤ n * 18)
    (t3 : 2 * (e8 + e9 + e10) ≤ n * 24)
    (t4 : 2 * (e7 + e8 + e9 + e10) ≤ n * 28)
    (t5 : 2 * (e6 + e7 + e8 + e9 + e10) ≤ n * 30)
    (t6 : 2 * (e5 + e6 + e7 + e8 + e9 + e10) ≤ n * 30)
    (t7 : 2 * (e4 + e5 + e6 + e7 + e8 + e9 + e10) ≤ n * 28)
    (t8 : 2 * (e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10) ≤ n * 24)
    (t9 : 2 * (e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10) ≤ n * 18)
    (t10 : 2 * (e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10) ≤ n * 10) :
    e0 ^ 2 + e1 ^ 2 + e2 ^ 2 + e3 ^ 2 + e4 ^ 2 + e5 ^ 2 + e6 ^ 2 + e7 ^ 2 + e8 ^ 2 + e9 ^ 2
        + e10 ^ 2 ≤ 110 * n ^ 2 ∧
    (e0 ^ 2 + e1 ^ 2 + e2 ^ 2 + e3 ^ 2 + e4 ^ 2 + e5 ^ 2 + e6 ^ 2 + e7 ^ 2 + e8 ^ 2 + e9 ^ 2
        + e10 ^ 2 = 110 * n ^ 2 →
      e0 = n * (-5) ∧ e1 = n * (-4) ∧ e2 = n * (-3) ∧ e3 = n * (-2) ∧ e4 = n * (-1) ∧ e5 = n * 0 ∧
      e6 = n * 1 ∧ e7 = n * 2 ∧ e8 = n * 3 ∧ e9 = n * 4 ∧ e10 = n * 5) := by
  -- the two summations by parts, as one identity (`hsum` supplies `T₁₁ = 0`)
  have key : 2 * (110 * n ^ 2 - (e0 ^ 2 + e1 ^ 2 + e2 ^ 2 + e3 ^ 2 + e4 ^ 2 + e5 ^ 2 + e6 ^ 2
        + e7 ^ 2 + e8 ^ 2 + e9 ^ 2 + e10 ^ 2))
      = (n * 10 - 2 * e10) * (e10 - e9)
        + (n * 18 - 2 * (e9 + e10)) * (e9 - e8)
        + (n * 24 - 2 * (e8 + e9 + e10)) * (e8 - e7)
        + (n * 28 - 2 * (e7 + e8 + e9 + e10)) * (e7 - e6)
        + (n * 30 - 2 * (e6 + e7 + e8 + e9 + e10)) * (e6 - e5)
        + (n * 30 - 2 * (e5 + e6 + e7 + e8 + e9 + e10)) * (e5 - e4)
        + (n * 28 - 2 * (e4 + e5 + e6 + e7 + e8 + e9 + e10)) * (e4 - e3)
        + (n * 24 - 2 * (e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10)) * (e3 - e2)
        + (n * 18 - 2 * (e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10)) * (e2 - e1)
        + (n * 10 - 2 * (e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10)) * (e1 - e0)
        + n * ((n * 10 - 2 * e10)
          + (n * 18 - 2 * (e9 + e10))
          + (n * 24 - 2 * (e8 + e9 + e10))
          + (n * 28 - 2 * (e7 + e8 + e9 + e10))
          + (n * 30 - 2 * (e6 + e7 + e8 + e9 + e10))
          + (n * 30 - 2 * (e5 + e6 + e7 + e8 + e9 + e10))
          + (n * 28 - 2 * (e4 + e5 + e6 + e7 + e8 + e9 + e10))
          + (n * 24 - 2 * (e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10))
          + (n * 18 - 2 * (e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10))
          + (n * 10 - 2 * (e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10))) := by
    linear_combination (-2 * (e0 - 5 * n)) * hsum
  -- every term on the right is `≥ 0`
  have p1 := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 m9)
  have p2 := mul_nonneg (sub_nonneg.2 t2) (sub_nonneg.2 m8)
  have p3 := mul_nonneg (sub_nonneg.2 t3) (sub_nonneg.2 m7)
  have p4 := mul_nonneg (sub_nonneg.2 t4) (sub_nonneg.2 m6)
  have p5 := mul_nonneg (sub_nonneg.2 t5) (sub_nonneg.2 m5)
  have p6 := mul_nonneg (sub_nonneg.2 t6) (sub_nonneg.2 m4)
  have p7 := mul_nonneg (sub_nonneg.2 t7) (sub_nonneg.2 m3)
  have p8 := mul_nonneg (sub_nonneg.2 t8) (sub_nonneg.2 m2)
  have p9 := mul_nonneg (sub_nonneg.2 t9) (sub_nonneg.2 m1)
  have p10 := mul_nonneg (sub_nonneg.2 t10) (sub_nonneg.2 m0)
  have hs : 0 ≤ (n * 10 - 2 * e10)
      + (n * 18 - 2 * (e9 + e10))
      + (n * 24 - 2 * (e8 + e9 + e10))
      + (n * 28 - 2 * (e7 + e8 + e9 + e10))
      + (n * 30 - 2 * (e6 + e7 + e8 + e9 + e10))
      + (n * 30 - 2 * (e5 + e6 + e7 + e8 + e9 + e10))
      + (n * 28 - 2 * (e4 + e5 + e6 + e7 + e8 + e9 + e10))
      + (n * 24 - 2 * (e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10))
      + (n * 18 - 2 * (e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10))
      + (n * 10 - 2 * (e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10)) := by linarith
  have pn := mul_nonneg hn.le hs
  refine ⟨by linarith, fun heq => ?_⟩
  -- equality: `n` times a sum of terms `≥ 0` is `≤ 0`, so every prefix bound is attained
  have hz : (n * 10 - 2 * e10)
      + (n * 18 - 2 * (e9 + e10))
      + (n * 24 - 2 * (e8 + e9 + e10))
      + (n * 28 - 2 * (e7 + e8 + e9 + e10))
      + (n * 30 - 2 * (e6 + e7 + e8 + e9 + e10))
      + (n * 30 - 2 * (e5 + e6 + e7 + e8 + e9 + e10))
      + (n * 28 - 2 * (e4 + e5 + e6 + e7 + e8 + e9 + e10))
      + (n * 24 - 2 * (e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10))
      + (n * 18 - 2 * (e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10))
      + (n * 10 - 2 * (e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10)) ≤ 0 := by
    by_contra hpos
    have := mul_pos hn (not_le.1 hpos)
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A sum over `Fin 11`, written out. -/
theorem sum_univ_eleven (f : Fin 11 → ℤ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_ofNat]

/-- Both results at once, for the coordinates listed in ascending order by `Tuple.sort`. -/
theorem sorted_bound (d : Fin 11 → ℤ) (n : ℤ) (hn : 0 < n)
    (hmin : ∀ S : Finset (Fin 11), Q d ≤ Q (shift d n S)) :
    Q d ≤ 10 * n ^ 2 ∧ (Q d = 10 * n ^ 2 →
      ∀ j : Fin 11, centred d (Tuple.sort (centred d) j) = n * (((j : ℕ) : ℤ) - 5)) := by
  set τ := Tuple.sort (centred d)
  set e : Fin 11 → ℤ := fun j => centred d (τ j)
  have hmono : Monotone e := Tuple.monotone_sort (centred d)
  -- the bound for a set of positions in the sorted list
  have hT : ∀ T : Finset (Fin 11), 2 * ∑ j ∈ T, e j ≤ n * (T.card * (11 - T.card)) := by
    intro T
    have h := subset_bound d n hn hmin (T.map τ.toEmbedding)
    simpa [Finset.sum_map, Finset.card_map] using h
  have hsum : ∑ j, e j = 0 := by
    rw [← sum_centred d]; exact Equiv.sum_comp τ (centred d)
  have hsq : ∑ j, e j ^ 2 = 11 * Q d := by
    rw [← sum_centred_sq d]; exact Equiv.sum_comp τ (fun i => centred d i ^ 2)
  rw [sum_univ_eleven] at hsum hsq
  have t1 := hT {10}
  have t2 := hT {9, 10}
  have t3 := hT {8, 9, 10}
  have t4 := hT {7, 8, 9, 10}
  have t5 := hT {6, 7, 8, 9, 10}
  have t6 := hT {5, 6, 7, 8, 9, 10}
  have t7 := hT {4, 5, 6, 7, 8, 9, 10}
  have t8 := hT {3, 4, 5, 6, 7, 8, 9, 10}
  have t9 := hT {2, 3, 4, 5, 6, 7, 8, 9, 10}
  have t10 := hT {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}
  simp only [Fin.isValue, sum_singleton, card_singleton, Nat.cast_one, Int.reduceSub, one_mul,
    mem_singleton, Fin.reduceEq, not_false_eq_true, sum_insert, card_insert_of_notMem,
    Nat.reduceAdd, Nat.cast_ofNat, Int.reduceMul, mem_insert, or_self, mul_one]
    at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  obtain ⟨hle, heq⟩ := sorted_eleven n (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8)
    (e 9) (e 10) hn
    (hmono (by decide)) (hmono (by decide)) (hmono (by decide)) (hmono (by decide))
    (hmono (by decide)) (hmono (by decide)) (hmono (by decide)) (hmono (by decide))
    (hmono (by decide)) (hmono (by decide)) hsum
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨by linarith, fun h j => ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := heq (by linarith)
  change e j = _
  fin_cases j <;> simp <;> linarith

/-- If no shift by `n` on a subset of the coordinates makes `Q` smaller, then `Q d ≤ 10·n²`. -/
theorem Q_le (d : Fin 11 → ℤ) (n : ℤ) (hn : 0 < n)
    (hmin : ∀ S : Finset (Fin 11), Q d ≤ Q (shift d n S)) : Q d ≤ 10 * n ^ 2 :=
  (sorted_bound d n hn hmin).1

/-- Equality `Q d = 10·n²` holds only when the centred coordinates `11·d i − Σ d` are
`n·(−5), n·(−4), …, n·5` in some order. -/
theorem eq_case (d : Fin 11 → ℤ) (n : ℤ) (hn : 0 < n)
    (hmin : ∀ S : Finset (Fin 11), Q d ≤ Q (shift d n S)) (h : Q d = 10 * n ^ 2) :
    ∃ σ : Equiv.Perm (Fin 11), ∀ i, 11 * d i - ∑ j, d j = n * (((σ i : ℕ) : ℤ) - 5) := by
  refine ⟨(Tuple.sort (centred d)).symm, fun i => ?_⟩
  have key := (sorted_bound d n hn hmin).2 h ((Tuple.sort (centred d)).symm i)
  rw [Equiv.apply_symm_apply] at key
  exact key

#print axioms Q_le
#print axioms eq_case

end Fermat.Zeta11.Covering
