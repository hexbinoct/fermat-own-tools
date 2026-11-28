import Fermat.Seven.Reduction
import Mathlib.Data.ZMod.Basic

/-!
# Exponent 7: descent on the quartic

Two equations feed each other:

* `(A)`  `U² = m⁴ + 294 m² k² − 343 k⁴`
* `(B)`  `N² = M⁴ − 147 M² e² + 5488 e⁴`

`A_to_B`: from `(m² + 147k²)² − U² = 2⁶·7³·k⁴`, split into two coprime factors, a solution of
`(A)` with `k ≠ 0` gives a solution of `(B)` with `e ∣ k`.

`B_to_A`: from `4N² − (2M² − 147e²)² = 7³·e⁴` a solution of `(B)` with `e ≠ 0` gives a solution of
`(A)` with `|m k| ≤ |e|`. The wrong-sign branch dies because `−1` is not a square modulo 7.

Since `|m| ≥ 2` in any solution of `(A)`, the product `|m k|` strictly decreases: infinite descent.
-/

namespace Fermat.Seven

/-! ### Small tools -/

theorem isCoprime_of_add_mul {A B : ℤ} (h : IsCoprime (A + B) (A * B)) : IsCoprime A B := by
  have h1 : IsCoprime (A + B) A := h.of_mul_right_left
  have h2 : IsCoprime (B + A * 1) A := by rwa [mul_one, add_comm]
  exact h2.of_add_mul_left_left.symm

theorem isCoprime_of_sub_mul {A B : ℤ} (h : IsCoprime (B - A) (A * B)) : IsCoprime A B := by
  have h1 : IsCoprime (B - A) A := h.of_mul_right_left
  have h2 : IsCoprime (B + A * (-1)) A := by rwa [mul_neg_one, ← sub_eq_add_neg]
  exact h2.of_add_mul_left_left.symm

/-- A prime power dividing a product of coprime numbers divides one of them. -/
theorem prime_pow_split {q : ℤ} (hq : Prime q) {G1 G2 : ℤ} (hcop : IsCoprime G1 G2) (j : ℕ)
    (h : q ^ j ∣ G1 * G2) : q ^ j ∣ G1 ∨ q ^ j ∣ G2 := by
  by_cases h1 : q ∣ G1
  · left
    have hc : IsCoprime q G2 := hcop.of_isCoprime_of_dvd_left h1
    exact (hc.pow_left).dvd_of_dvd_mul_right h
  · right
    have hc : IsCoprime q G1 := hq.coprime_iff_not_dvd.mpr h1
    exact (hc.pow_left).dvd_of_dvd_mul_left h

/-- Coprime numbers whose product is a fourth power are fourth powers, with a common sign. -/
theorem fourth_split {X Y E : ℤ} (hcop : IsCoprime X Y) (hE : E ≠ 0) (h : X * Y = E ^ 4) :
    ∃ u v : ℤ, u ^ 2 * v ^ 2 = E ^ 2 ∧
      ((X = u ^ 4 ∧ Y = v ^ 4) ∨ (X = -u ^ 4 ∧ Y = -v ^ 4)) := by
  obtain ⟨u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop h
  obtain ⟨v, hv⟩ := exists_associated_pow_of_mul_eq_pow' hcop.symm (by rw [mul_comm]; exact h)
  rw [Int.associated_iff] at hu hv
  have hE4 : 0 < E ^ 4 := by positivity
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hv4 : 0 ≤ v ^ 4 := by positivity
  have hsq : ∀ {a b : ℤ}, a = u ^ 4 → b = v ^ 4 → a * b = E ^ 4 → u ^ 2 * v ^ 2 = E ^ 2 := by
    intro a b ha hb hab
    have : (u ^ 2 * v ^ 2) ^ 2 = (E ^ 2) ^ 2 := by
      rw [ha, hb] at hab
      linear_combination hab
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp this
  refine ⟨u, v, ?_, ?_⟩
  · rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hsq hu.symm hv.symm h
    · exfalso
      have : X * Y = -(u ^ 4 * v ^ 4) := by rw [← hu, hv]; ring
      nlinarith [mul_nonneg hu4 hv4]
    · exfalso
      have : X * Y = -(u ^ 4 * v ^ 4) := by rw [← hv, hu]; ring
      nlinarith [mul_nonneg hu4 hv4]
    · exact hsq (a := -X) (b := -Y) (by linarith) (by linarith) (by linarith)
  · rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact Or.inl ⟨hu.symm, hv.symm⟩
    · exfalso
      have : X * Y = -(u ^ 4 * v ^ 4) := by rw [← hu, hv]; ring
      nlinarith [mul_nonneg hu4 hv4]
    · exfalso
      have : X * Y = -(u ^ 4 * v ^ 4) := by rw [← hv, hu]; ring
      nlinarith [mul_nonneg hu4 hv4]
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- If `N² = 7³·c` then `7 ∣ c` (the exponent of 7 in a square is even). -/
theorem seven_dvd_of_sq {N c : ℤ} (h : N ^ 2 = 343 * c) : (7 : ℤ) ∣ c := by
  have h1 : (7 : ℤ) ∣ N := prime_seven.dvd_of_dvd_pow ⟨49 * c, by rw [h]; ring⟩
  obtain ⟨N1, rfl⟩ := h1
  have h2 : N1 ^ 2 = 7 * c := by linarith
  have h3 : (7 : ℤ) ∣ N1 := prime_seven.dvd_of_dvd_pow ⟨c, h2⟩
  obtain ⟨N2, rfl⟩ := h3
  exact ⟨N2 ^ 2, by linarith⟩

theorem sq_mod_eight (t : ℤ) : t ^ 2 % 8 = 0 ∨ t ^ 2 % 8 = 1 ∨ t ^ 2 % 8 = 4 := by
  have h : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨ t % 8 = 4 ∨ t % 8 = 5 ∨
      t % 8 = 6 ∨ t % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem odd_sq {m : ℤ} (h : Odd m) : ∃ a : ℤ, m ^ 2 = 8 * a + 1 := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self i
  exact ⟨j, by linear_combination 4 * hj⟩

theorem not_isUnit_two : ¬ IsUnit (2 : ℤ) := by
  rw [Int.isUnit_iff]; omega

theorem not_isUnit_seven : ¬ IsUnit (7 : ℤ) := by
  rw [Int.isUnit_iff]; omega

/-! ### Equation (A): preliminary facts -/

/-- `m` and `k` cannot both be odd (a contradiction modulo 128). -/
theorem not_both_odd {m k U : ℤ} (hm : Odd m) (hk : Odd k)
    (hU : U ^ 2 = m ^ 4 + 294 * m ^ 2 * k ^ 2 - 343 * k ^ 4) : False := by
  obtain ⟨a, ha⟩ := odd_sq hm
  obtain ⟨b, hb⟩ := odd_sq hk
  have h1 : U ^ 2 = 16 * (4 * (a ^ 2 + 294 * a * b - 343 * b ^ 2) + 148 * a - 196 * b - 3) := by
    have e4 : m ^ 4 = (m ^ 2) ^ 2 := by ring
    have f4 : k ^ 4 = (k ^ 2) ^ 2 := by ring
    rw [hU, e4, f4, ha, hb]
    ring
  have h4 : (4 : ℤ) ∣ U := by
    have : (4 : ℤ) ^ 2 ∣ U ^ 2 :=
      ⟨4 * (a ^ 2 + 294 * a * b - 343 * b ^ 2) + 148 * a - 196 * b - 3, by rw [h1]; ring⟩
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp this
  obtain ⟨U1, rfl⟩ := h4
  have h2 : U1 ^ 2 = 4 * (a ^ 2 + 294 * a * b - 343 * b ^ 2) + 148 * a - 196 * b - 3 := by
    linarith
  obtain ⟨ja, hja⟩ := Int.even_mul_succ_self a
  obtain ⟨jb, hjb⟩ := Int.even_mul_succ_self b
  have h3 : U1 ^ 2 = 8 * (ja - jb + 147 * a * b - 171 * b ^ 2 + 18 * a - 24 * b) - 3 := by
    linear_combination h2 + 4 * hja - 4 * hjb
  generalize ja - jb + 147 * a * b - 171 * b ^ 2 + 18 * a - 24 * b = T at h3
  have := sq_mod_eight U1
  omega

theorem not_seven_dvd_m {m k U : ℤ} (hmk : IsCoprime m k)
    (hU : U ^ 2 = m ^ 4 + 294 * m ^ 2 * k ^ 2 - 343 * k ^ 4) : ¬ (7 : ℤ) ∣ m := by
  rintro ⟨m1, rfl⟩
  have h7k : ¬ (7 : ℤ) ∣ k := fun h =>
    not_isUnit_seven (hmk.isUnit_of_dvd' (dvd_mul_right 7 m1) h)
  obtain ⟨c, hc⟩ := seven_dvd_of_sq (N := U) (c := 7 * m1 ^ 4 + 42 * m1 ^ 2 * k ^ 2 - k ^ 4)
    (by rw [hU]; ring)
  have : (7 : ℤ) ∣ k ^ 4 := ⟨m1 ^ 4 + 6 * m1 ^ 2 * k ^ 2 - c, by linarith⟩
  exact h7k (prime_seven.dvd_of_dvd_pow this)

/-- In a solution of (A) with `k ≠ 0` we have `|m| ≥ 2`. -/
theorem four_le_sq {m k U : ℤ} (hk : k ≠ 0)
    (hU : U ^ 2 = m ^ 4 + 294 * m ^ 2 * k ^ 2 - 343 * k ^ 4) : 4 ≤ m ^ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have hk2 : 1 ≤ k ^ 2 := by
    have : 0 < k ^ 2 := by positivity
    omega
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  have hmle : m ^ 2 ≤ 1 := by
    -- m² < 4 and m² is a perfect square
    have h1 : m ≤ 1 := by nlinarith
    have h2 : -1 ≤ m := by nlinarith
    nlinarith
  have hU2 : 0 ≤ U ^ 2 := sq_nonneg U
  have e4 : m ^ 4 = (m ^ 2) ^ 2 := by ring
  have f4 : k ^ 4 = (k ^ 2) ^ 2 := by ring
  rw [e4, f4] at hU
  nlinarith [mul_le_mul_of_nonneg_right hmle (sq_nonneg k), mul_self_nonneg (k ^ 2 - 1)]

/-! ### Step 1: from (A) to (B) -/

/-- Splitting `A·B = 2⁴·7³·k⁴` for coprime positive `A`, `B` with `A` even. -/
theorem split_step {A B k : ℤ} (hcop : IsCoprime A B) (hA : 0 < A) (hB : 0 < B) (hk : k ≠ 0)
    (hAB : A * B = 5488 * k ^ 4) (h2 : (2 : ℤ) ∣ A) :
    ∃ u v : ℤ, u ^ 2 * v ^ 2 = k ^ 2 ∧
      ((A = 5488 * u ^ 4 ∧ B = v ^ 4) ∨ (A = 16 * u ^ 4 ∧ B = 343 * v ^ 4)) := by
  have h16 : (2 : ℤ) ^ 4 ∣ A := by
    rcases prime_pow_split Int.prime_two hcop 4 ⟨343 * k ^ 4, by rw [hAB]; ring⟩ with h | h
    · exact h
    · exfalso
      have h2B : (2 : ℤ) ∣ B := dvd_trans ⟨8, by norm_num⟩ h
      exact not_isUnit_two (hcop.isUnit_of_dvd' h2 h2B)
  obtain ⟨A1, rfl⟩ := h16
  have hcop1 : IsCoprime A1 B := hcop.of_mul_left_right
  have hA1B : A1 * B = 343 * k ^ 4 := by linarith
  have hA1 : 0 < A1 := by linarith
  rcases prime_pow_split prime_seven hcop1 3 ⟨k ^ 4, by rw [hA1B]; ring⟩ with h | h
  · obtain ⟨A2, rfl⟩ := h
    have hcop2 : IsCoprime A2 B := hcop1.of_mul_left_right
    have hA2B : A2 * B = k ^ 4 := by linarith
    obtain ⟨u, v, huv, hcase⟩ := fourth_split hcop2 hk hA2B
    refine ⟨u, v, huv, Or.inl ?_⟩
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [h1]; ring, h2⟩
    · exfalso
      have : 0 ≤ v ^ 4 := by positivity
      linarith
  · obtain ⟨B1, rfl⟩ := h
    have hcop2 : IsCoprime A1 B1 := hcop1.of_mul_right_right
    have hA1B1 : A1 * B1 = k ^ 4 := by linarith
    obtain ⟨u, v, huv, hcase⟩ := fourth_split hcop2 hk hA1B1
    refine ⟨u, v, huv, Or.inr ?_⟩
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
    · exfalso
      have : 0 ≤ u ^ 4 := by positivity
      linarith

theorem sq_le_of_mul {u v k : ℤ} (hk : k ≠ 0) (h : u ^ 2 * v ^ 2 = k ^ 2) :
    u ≠ 0 ∧ v ≠ 0 ∧ u ^ 2 ≤ k ^ 2 ∧ v ^ 2 ≤ k ^ 2 := by
  have hk2 : 0 < k ^ 2 := by positivity
  have hu : u ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have hv : v ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have hu2 : 1 ≤ u ^ 2 := by
    have : 0 < u ^ 2 := by positivity
    omega
  have hv2 : 1 ≤ v ^ 2 := by
    have : 0 < v ^ 2 := by positivity
    omega
  refine ⟨hu, hv, ?_, ?_⟩ <;> nlinarith

theorem A_to_B_aux {m k A B : ℤ} (hk : k ≠ 0) (hcop : IsCoprime A B) (hA : 0 < A) (hB : 0 < B)
    (hsum : A + B = m ^ 2 + 147 * k ^ 2) (hAB : A * B = 5488 * k ^ 4) (h2 : (2 : ℤ) ∣ A) :
    ∃ M e N : ℤ, IsCoprime M e ∧ e ≠ 0 ∧ e ^ 2 ≤ k ^ 2 ∧
      N ^ 2 = M ^ 4 - 147 * M ^ 2 * e ^ 2 + 5488 * e ^ 4 := by
  obtain ⟨u, v, huv, hcase⟩ := split_step hcop hA hB hk hAB h2
  obtain ⟨hu, hv, hule, hvle⟩ := sq_le_of_mul hk huv
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- A = 5488 u⁴, B = v⁴ : (M, e, N) = (v, u, m)
    refine ⟨v, u, m, ?_, hu, hule, ?_⟩
    · have h1 : IsCoprime (u ^ 4) (v ^ 4) := hcop.of_mul_left_right
      exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp h1.symm
    · linear_combination -hsum + 147 * huv
  · -- A = 16 u⁴, B = 343 v⁴ : (M, e, N) = (4u, v, 4m)
    refine ⟨4 * u, v, 4 * m, ?_, hv, hvle, ?_⟩
    · have h1 : IsCoprime (16 * u ^ 4) (v ^ 4) := hcop.of_mul_right_right
      have h2 : IsCoprime (16 * u ^ 4) v := (IsCoprime.pow_right_iff (by norm_num)).mp h1
      have h3 : IsCoprime (4 * u * (4 * u ^ 3)) v := by
        convert h2 using 1
        ring
      exact h3.of_mul_left_left
    · linear_combination -16 * hsum + 2352 * huv

/-- **Step 1.** -/
theorem A_to_B {m k U : ℤ} (hmk : IsCoprime m k) (hk : k ≠ 0)
    (hU : U ^ 2 = m ^ 4 + 294 * m ^ 2 * k ^ 2 - 343 * k ^ 4) :
    ∃ M e N : ℤ, IsCoprime M e ∧ e ≠ 0 ∧ e ^ 2 ≤ k ^ 2 ∧
      N ^ 2 = M ^ 4 - 147 * M ^ 2 * e ^ 2 + 5488 * e ^ 4 := by
  have h7m := not_seven_dvd_m hmk hU
  -- exactly one of m, k is even, so P = m² + 147k² and U are odd
  have hPodd : Odd (m ^ 2 + 147 * k ^ 2) := by
    rcases Int.even_or_odd m with hm | hm <;> rcases Int.even_or_odd k with hk' | hk'
    · exact (not_isUnit_two (hmk.isUnit_of_dvd' hm.two_dvd hk'.two_dvd)).elim
    · exact Even.add_odd (Int.even_pow.mpr ⟨hm, by norm_num⟩) (Odd.mul (by decide) hk'.pow)
    · exact Odd.add_even hm.pow ((Int.even_pow.mpr ⟨hk', by norm_num⟩).mul_left _)
    · exact (not_both_odd hm hk' hU).elim
  have hfac : (m ^ 2 + 147 * k ^ 2 - U) * (m ^ 2 + 147 * k ^ 2 + U) = 21952 * k ^ 4 := by
    linear_combination -hU
  have hUodd : Odd U := by
    have h1 : Odd (U ^ 2) := by
      have : U ^ 2 = (m ^ 2 + 147 * k ^ 2) ^ 2 - 21952 * k ^ 4 := by linear_combination hU
      rw [this]
      exact Odd.sub_even hPodd.pow (Even.mul_right (by decide) _)
    exact (Int.odd_pow' two_ne_zero).mp h1
  obtain ⟨A, hA⟩ := (hPodd.sub_odd hUodd).two_dvd
  obtain ⟨B, hB⟩ := (hPodd.add_odd hUodd).two_dvd
  have hsum : A + B = m ^ 2 + 147 * k ^ 2 := by linarith
  have hAB : A * B = 5488 * k ^ 4 := by
    rw [hA, hB] at hfac
    linarith
  -- A and B are coprime
  have hcop : IsCoprime A B := by
    apply isCoprime_of_add_mul
    rw [hsum, hAB]
    have c2 : IsCoprime (m ^ 2 + 147 * k ^ 2) 2 := by
      obtain ⟨j, hj⟩ := hPodd
      exact ⟨1, -j, by linarith⟩
    have c7 : IsCoprime (m ^ 2 + 147 * k ^ 2) 7 := by
      refine (prime_seven.coprime_iff_not_dvd.mpr ?_).symm
      rintro ⟨c, hc⟩
      exact h7m (prime_seven.dvd_of_dvd_pow (n := 2) ⟨c - 21 * k ^ 2, by linarith⟩)
    have ck : IsCoprime (m ^ 2 + 147 * k ^ 2) k := by
      have := (hmk.pow_left (m := 2)).add_mul_left_left (147 * k)
      convert this using 1
      ring
    have := ((c2.pow_right (n := 4)).mul_right (c7.pow_right (n := 3))).mul_right
      (ck.pow_right (n := 4))
    convert this using 1
    norm_num
  have hk4 : 0 < k ^ 4 := by positivity
  have hPpos : 0 < m ^ 2 + 147 * k ^ 2 := by positivity
  have hpos : 0 < A ∧ 0 < B := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos (by rw [hAB]; positivity : 0 < A * B) with h | h
    · exact h
    · exfalso; linarith [h.1, h.2]
  rcases Int.prime_two.dvd_mul.mp (⟨2744 * k ^ 4, by rw [hAB]; ring⟩ : (2 : ℤ) ∣ A * B) with h2 | h2
  · exact A_to_B_aux hk hcop hpos.1 hpos.2 hsum hAB h2
  · exact A_to_B_aux (m := m) hk hcop.symm hpos.2 hpos.1 (by linarith) (by linarith) h2

/-! ### Step 2: from (B) back to (A) -/

/-- Splitting `G₁·G₂ = 7³·E⁴` for coprime `G₁`, `G₂`. -/
theorem core {G1 G2 E : ℤ} (hcop : IsCoprime G1 G2) (hE : E ≠ 0) (h : G1 * G2 = 343 * E ^ 4) :
    ∃ u v : ℤ, u ^ 2 * v ^ 2 = E ^ 2 ∧ ¬ (7 : ℤ) ∣ v ∧
      (G2 - G1 = v ^ 4 - 343 * u ^ 4 ∨ G2 - G1 = -(v ^ 4 - 343 * u ^ 4)) := by
  rcases prime_pow_split prime_seven hcop 3 ⟨E ^ 4, by rw [h]; ring⟩ with h7 | h7
  · obtain ⟨G, rfl⟩ := h7
    have hcop' : IsCoprime G G2 := hcop.of_mul_left_right
    have h7G2 : ¬ (7 : ℤ) ∣ G2 := fun hd =>
      not_isUnit_seven (hcop.isUnit_of_dvd' ⟨49 * G, by ring⟩ hd)
    obtain ⟨u, v, huv, hcase⟩ := fourth_split hcop' hE (by linarith : G * G2 = E ^ 4)
    refine ⟨u, v, huv, ?_, ?_⟩
    · intro hv
      apply h7G2
      rcases hcase with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [h2]; exact dvd_pow hv (by norm_num)
      · rw [h2]; exact (dvd_pow hv (by norm_num)).neg_right
    · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]; ring
      · right; rw [h1, h2]; ring
  · obtain ⟨G, rfl⟩ := h7
    have hcop' : IsCoprime G1 G := hcop.of_mul_right_right
    have h7G1 : ¬ (7 : ℤ) ∣ G1 := fun hd =>
      not_isUnit_seven (hcop.isUnit_of_dvd' hd ⟨49 * G, by ring⟩)
    obtain ⟨v, u, hvu, hcase⟩ := fourth_split hcop' hE (by linarith : G1 * G = E ^ 4)
    refine ⟨u, v, by linarith, ?_, ?_⟩
    · intro hv
      apply h7G1
      rcases hcase with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1]; exact dvd_pow hv (by norm_num)
      · rw [h1]; exact (dvd_pow hv (by norm_num)).neg_right
    · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; rw [h1, h2]; ring
      · left; rw [h1, h2]; ring

theorem not_seven_dvd_M {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N ^ 2 = M ^ 4 - 147 * M ^ 2 * e ^ 2 + 5488 * e ^ 4) : ¬ (7 : ℤ) ∣ M := by
  rintro ⟨M1, rfl⟩
  have h7e : ¬ (7 : ℤ) ∣ e := fun h =>
    not_isUnit_seven (hMe.isUnit_of_dvd' (dvd_mul_right 7 M1) h)
  obtain ⟨c, hc⟩ := seven_dvd_of_sq (N := N) (c := 7 * M1 ^ 4 - 21 * M1 ^ 2 * e ^ 2 + 16 * e ^ 4)
    (by rw [hN]; ring)
  have h16 : (7 : ℤ) ∣ 16 * e ^ 4 := ⟨c - M1 ^ 4 + 3 * M1 ^ 2 * e ^ 2, by linarith⟩
  rcases prime_seven.dvd_mul.mp h16 with h | h
  · omega
  · exact h7e (prime_seven.dvd_of_dvd_pow h)

/-- The wrong-sign branch: `c·M² + v⁴ ≡ 0 (mod 7)` forces `7 ∣ v` when `c` is a nonzero square. -/
theorem seven_dvd_of_sum {M v t : ℤ} (h : M ^ 2 + v ^ 4 = 7 * t) : (7 : ℤ) ∣ v := by
  have hc := congrArg (Int.cast : ℤ → ZMod 7) h
  push_cast at hc
  have h7 : ((7 : ℤ) : ZMod 7) = 0 := by decide
  have h7' : (7 : ZMod 7) = 0 := by decide
  rw [h7', zero_mul] at hc
  have key : ∀ a b : ZMod 7, a ^ 2 + b ^ 4 = 0 → b = 0 := by decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd v 7).mp (key _ _ hc)

/-- **Step 2.** -/
theorem B_to_A {M e N : ℤ} (hMe : IsCoprime M e) (he : e ≠ 0)
    (hN : N ^ 2 = M ^ 4 - 147 * M ^ 2 * e ^ 2 + 5488 * e ^ 4) :
    ∃ m k U : ℤ, k ≠ 0 ∧ m ^ 2 * k ^ 2 ≤ e ^ 2 ∧
      U ^ 2 = m ^ 4 + 294 * m ^ 2 * k ^ 2 - 343 * k ^ 4 := by
  have h7M := not_seven_dvd_M hMe hN
  rcases Int.even_or_odd e with heven | hodd
  · -- e = 2 e₁ : (N − W)(N + W) = 4·7³·e₁⁴ with W = M² − 294 e₁²
    obtain ⟨e1, he1⟩ := heven.two_dvd
    subst he1
    have he1 : e1 ≠ 0 := by rintro rfl; exact he (by ring)
    have hMe1 : IsCoprime M e1 := hMe.of_mul_right_right
    have hModd : Odd M := by
      rcases Int.even_or_odd M with h | h
      · exact (not_isUnit_two (hMe.isUnit_of_dvd' h.two_dvd (dvd_mul_right 2 e1))).elim
      · exact h
    have hWodd : Odd (M ^ 2 - 294 * e1 ^ 2) := Odd.sub_even hModd.pow (Even.mul_right (by decide) _)
    have hfac : (N - (M ^ 2 - 294 * e1 ^ 2)) * (N + (M ^ 2 - 294 * e1 ^ 2)) = 1372 * e1 ^ 4 := by
      linear_combination hN
    have hNodd : Odd N := by
      have h1 : Odd (N ^ 2) := by
        have : N ^ 2 = (M ^ 2 - 294 * e1 ^ 2) ^ 2 + 1372 * e1 ^ 4 := by linear_combination hN
        rw [this]
        exact Odd.add_even hWodd.pow (Even.mul_right (by decide) _)
      exact (Int.odd_pow' two_ne_zero).mp h1
    obtain ⟨G1, hG1⟩ := (hNodd.sub_odd hWodd).two_dvd
    obtain ⟨G2, hG2⟩ := (hNodd.add_odd hWodd).two_dvd
    have hdiff : G2 - G1 = M ^ 2 - 294 * e1 ^ 2 := by linarith
    have hprod : G1 * G2 = 343 * e1 ^ 4 := by
      rw [hG1, hG2] at hfac
      linarith
    have hcop : IsCoprime G1 G2 := by
      apply isCoprime_of_sub_mul
      rw [hdiff, hprod]
      have c7 : IsCoprime (M ^ 2 - 294 * e1 ^ 2) 7 := by
        refine (prime_seven.coprime_iff_not_dvd.mpr ?_).symm
        rintro ⟨c, hc⟩
        exact h7M (prime_seven.dvd_of_dvd_pow (n := 2) ⟨c + 42 * e1 ^ 2, by linarith⟩)
      have ce : IsCoprime (M ^ 2 - 294 * e1 ^ 2) e1 := by
        have := (hMe1.pow_left (m := 2)).add_mul_left_left (-294 * e1)
        convert this using 1
        ring
      have := (c7.pow_right (n := 3)).mul_right (ce.pow_right (n := 4))
      convert this using 1
      norm_num
    obtain ⟨u, v, huv, h7v, hcase⟩ := core hcop he1 hprod
    obtain ⟨hu, -, -, -⟩ := sq_le_of_mul he1 huv
    rcases hcase with hc | hc
    · refine ⟨v, u, M, hu, ?_, ?_⟩
      · have : 0 ≤ e1 ^ 2 := sq_nonneg e1
        nlinarith
      · linear_combination -hdiff + hc - 294 * huv
    · exfalso
      apply h7v
      exact seven_dvd_of_sum (M := M) (v := v) (t := 42 * e1 ^ 2 + 49 * u ^ 4) (by linarith)
  · -- e odd : (2N − W)(2N + W) = 7³·e⁴ with W = 2M² − 147 e²
    have hfac : (2 * N - (2 * M ^ 2 - 147 * e ^ 2)) * (2 * N + (2 * M ^ 2 - 147 * e ^ 2)) =
        343 * e ^ 4 := by
      linear_combination 4 * hN
    have hcop : IsCoprime (2 * N - (2 * M ^ 2 - 147 * e ^ 2)) (2 * N + (2 * M ^ 2 - 147 * e ^ 2)) := by
      apply isCoprime_of_sub_mul
      rw [hfac]
      have hd : 2 * N + (2 * M ^ 2 - 147 * e ^ 2) - (2 * N - (2 * M ^ 2 - 147 * e ^ 2)) =
          4 * M ^ 2 - 294 * e ^ 2 := by ring
      rw [hd]
      have c7 : IsCoprime (4 * M ^ 2 - 294 * e ^ 2) 7 := by
        refine (prime_seven.coprime_iff_not_dvd.mpr ?_).symm
        rintro ⟨c, hc⟩
        have h4 : (7 : ℤ) ∣ 4 * M ^ 2 := ⟨c + 42 * e ^ 2, by linarith⟩
        rcases prime_seven.dvd_mul.mp h4 with h | h
        · omega
        · exact h7M (prime_seven.dvd_of_dvd_pow h)
      have c2e : IsCoprime (4 : ℤ) e := by
        obtain ⟨j, hj⟩ := hodd
        exact ⟨-(j ^ 2 + j), 2 * j + 1, by rw [hj]; ring⟩
      have ce : IsCoprime (4 * M ^ 2 - 294 * e ^ 2) e := by
        have := (c2e.mul_left (hMe.pow_left (m := 2))).add_mul_left_left (-294 * e)
        convert this using 1
        ring
      have := (c7.pow_right (n := 3)).mul_right (ce.pow_right (n := 4))
      convert this using 1
      norm_num
    obtain ⟨u, v, huv, h7v, hcase⟩ := core hcop he hfac
    obtain ⟨hu, -, -, -⟩ := sq_le_of_mul he huv
    have hd : 2 * N + (2 * M ^ 2 - 147 * e ^ 2) - (2 * N - (2 * M ^ 2 - 147 * e ^ 2)) =
        4 * M ^ 2 - 294 * e ^ 2 := by ring
    rw [hd] at hcase
    rcases hcase with hc | hc
    · refine ⟨v, u, 2 * M, hu, by linarith, ?_⟩
      linear_combination hc - 294 * huv
    · exfalso
      apply h7v
      exact seven_dvd_of_sum (M := 2 * M) (v := v) (t := 42 * e ^ 2 + 49 * u ^ 4) (by linarith)

/-! ### The descent -/

theorem quartic_aux : ∀ (n : ℕ) (m k U : ℤ), (m * k).natAbs ≤ n → k ≠ 0 →
    U ^ 2 = m ^ 4 + 294 * m ^ 2 * k ^ 2 - 343 * k ^ 4 → False := by
  intro n
  induction n with
  | zero =>
    intro m k U hn hk hU
    have hmk : m * k = 0 := by omega
    have hm : m = 0 := by
      rcases mul_eq_zero.mp hmk with h | h
      · exact h
      · exact absurd h hk
    have := four_le_sq hk hU
    rw [hm] at this
    norm_num at this
  | succ n ih =>
    intro m k U hn hk hU
    -- divide out the common factor
    have hgpos : 0 < Int.gcd m k := Int.gcd_pos_of_ne_zero_right m hk
    obtain ⟨m0, k0, hg1, hm, hk'⟩ := Int.exists_gcd_one hgpos
    generalize (Int.gcd m k : ℤ) = g at hm hk'
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hk'
      exact hk hk'
    have hk0 : k0 ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hk'
      exact hk hk'
    have hcop : IsCoprime m0 k0 := Int.isCoprime_iff_gcd_eq_one.mpr hg1
    have hU' : U ^ 2 = (g ^ 2) ^ 2 * (m0 ^ 4 + 294 * m0 ^ 2 * k0 ^ 2 - 343 * k0 ^ 4) := by
      rw [hU, hm, hk']
      ring
    have hgU : g ^ 2 ∣ U := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_, hU'⟩
    obtain ⟨U0, rfl⟩ := hgU
    have hU0 : U0 ^ 2 = m0 ^ 4 + 294 * m0 ^ 2 * k0 ^ 2 - 343 * k0 ^ 4 := by
      have hg4 : (g ^ 2) ^ 2 ≠ 0 := by positivity
      apply mul_left_cancel₀ hg4
      rw [← hU']
      ring
    -- two descent steps
    have hm4 := four_le_sq hk0 hU0
    obtain ⟨M, e, N, hMe, he, hele, hN⟩ := A_to_B hcop hk0 hU0
    obtain ⟨m', k', U', hk'0, hle, hU''⟩ := B_to_A hMe he hN
    refine ih m' k' U' ?_ hk'0 hU''
    -- |m' k'| < |m₀ k₀| ≤ |m k| ≤ n + 1
    have hk02 : 0 < k0 ^ 2 := by positivity
    have h1 : (m' * k') ^ 2 < (m0 * k0) ^ 2 := by
      have : (m' * k') ^ 2 = m' ^ 2 * k' ^ 2 := by ring
      have : (m0 * k0) ^ 2 = m0 ^ 2 * k0 ^ 2 := by ring
      nlinarith
    have h2 : (m' * k').natAbs < (m0 * k0).natAbs := Int.natAbs_lt_iff_sq_lt.mpr h1
    have h3 : (m0 * k0).natAbs ≤ (m * k).natAbs := by
      rw [hm, hk']
      have : m0 * g * (k0 * g) = m0 * k0 * (g * g) := by ring
      rw [this, Int.natAbs_mul (m0 * k0) (g * g)]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (mul_ne_zero hg0 hg0))
    omega

/-- **The quartic has only its trivial solutions.** -/
theorem quartic : Quartic := by
  intro U m k hU
  by_contra hk
  exact quartic_aux _ m k U le_rfl hk hU

/-- **Fermat's Last Theorem for the exponent 7.** -/
theorem fermatLastTheoremSeven : FermatLastTheoremFor 7 :=
  fermatLastTheoremFor_seven_of_quartic quartic

end Fermat.Seven

#print axioms Fermat.Seven.fermatLastTheoremSeven
