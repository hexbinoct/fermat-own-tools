import Mathlib

/-!
# Barriers: machine-checked reasons why some routes cannot work

Each statement here is a small fact that kills a whole family of would-be proofs.
-/

namespace Fermat

/-! ## Path E: "do for integers what the tangent method does for polynomials"

For polynomials Fermat's Last Theorem is easy, and the proof is a degree count on derivatives
(Mason–Stothers). Mathlib has it: -/

example {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n) (chn : (n : k) ≠ 0) :
    FermatLastTheoremWith' (Polynomial k) n :=
  fermatLastTheoremWith'_polynomial hn chn

/-- ...but the integers admit no derivative at all: an additive map obeying the product rule
is identically zero. Any transfer of the polynomial proof must give up additivity or the
product rule, and the proof needs both. -/
theorem no_derivation_on_int (D : ℤ → ℤ) (hadd : ∀ a b, D (a + b) = D a + D b)
    (hmul : ∀ a b, D (a * b) = a * D b + b * D a) : ∀ n, D n = 0 := by
  have h1 : D 1 = 0 := by
    have := hmul 1 1
    simp only [mul_one, one_mul] at this
    linarith
  have h0 : D 0 = 0 := by
    have := hadd 0 0
    simp only [add_zero] at this
    linarith
  have hneg : ∀ a, D (-a) = -D a := by
    intro a
    have := hadd a (-a)
    rw [add_neg_cancel, h0] at this
    linarith
  have hnat : ∀ n : ℕ, D n = 0 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ k ih => rw [Nat.cast_succ, hadd, ih, h1, add_zero]
  intro n
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hnat k
  · rw [hneg, hnat, neg_zero]

/-! ## The unit barrier

Any argument that uses only ring axioms, unique factorisation and divisibility would apply
verbatim in the Eisenstein integers `ℤ[ω]` (a unique factorisation domain Fermat-style descent
is perfectly at home in). There the theorem is *false* for every exponent prime to 3. -/

/-- In any commutative ring with a primitive cube root of unity, `(1, ω, ω²)` solves
`x ^ n + y ^ n + z ^ n = 0` for every `n` not divisible by 3. -/
theorem cubeRoot_solution {R : Type*} [CommRing R] (ω : R) (h : ω ^ 2 + ω + 1 = 0) (n : ℕ)
    (hn : ¬ 3 ∣ n) : 1 ^ n + ω ^ n + (ω ^ 2) ^ n = 0 := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * h
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 3 * k + 1 ∨ n = 3 * k + 2 := ⟨n / 3, by omega⟩
  · subst hk
    have e1 : ω ^ (3 * k + 1) = ω := by rw [pow_add, pow_mul, h3, one_pow, one_mul, pow_one]
    have e2 : (ω ^ 2) ^ (3 * k + 1) = ω ^ 2 := by
      rw [← pow_mul, show 2 * (3 * k + 1) = 3 * (2 * k) + 2 by ring, pow_add, pow_mul, h3,
        one_pow, one_mul]
    rw [e1, e2, one_pow]
    linear_combination h
  · subst hk
    have e1 : ω ^ (3 * k + 2) = ω ^ 2 := by rw [pow_add, pow_mul, h3, one_pow, one_mul]
    have e2 : (ω ^ 2) ^ (3 * k + 2) = ω := by
      rw [← pow_mul, show 2 * (3 * k + 2) = 3 * (2 * k + 1) + 1 by ring, pow_add, pow_mul, h3,
        one_pow, one_mul, pow_one]
    rw [e1, e2, one_pow]
    linear_combination h

/-! ## Path A: congruences. The same cube roots of unity exist modulo every prime
`q ≡ 1 (mod 3)`, so the equation is solvable in units modulo all of those. -/

/-- Modulo a prime `q ≡ 1 (mod 3)` there are nonzero `u, v, w` with `u^n + v^n + w^n = 0`,
for every exponent `n` prime to 3. -/
theorem exists_unit_solution_mod {q : ℕ} [Fact q.Prime] (hq : q % 3 = 1) (n : ℕ)
    (hn : ¬ 3 ∣ n) :
    ∃ u v w : ZMod q, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ u ^ n + v ^ n + w ^ n = 0 := by
  -- a primitive cube root of unity exists because 3 ∣ q - 1
  have hq3 : q ≠ 3 := by rintro rfl; simp at hq
  have hdiv : 3 ∣ Fintype.card (ZMod q)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out)]
    omega
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hdiv
  have hg3 : (g : ZMod q) ^ 3 = 1 := by
    have := pow_orderOf_eq_one g
    rw [hg] at this
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  have hg1 : (g : ZMod q) ≠ 1 := by
    intro h1
    have : g = 1 := Units.ext h1
    rw [this, orderOf_one] at hg
    norm_num at hg
  have hω : (g : ZMod q) ^ 2 + g + 1 = 0 := by
    have hfac : ((g : ZMod q) - 1) * ((g : ZMod q) ^ 2 + g + 1) = 0 := by
      linear_combination hg3
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hg1
    · exact h
  exact ⟨1, g, (g : ZMod q) ^ 2, one_ne_zero, g.ne_zero, pow_ne_zero _ g.ne_zero,
    cubeRoot_solution _ hω n hn⟩

/-! ## The algebraic identities behind Paths B and C, checked by `ring` -/

/-- Cauchy's identity, `p = 3`: the cofactor is `1`. -/
theorem cauchy3 (x y z : ℤ) :
    (x + y + z) ^ 3 - x ^ 3 - y ^ 3 - z ^ 3 = 3 * (x + y) * (y + z) * (z + x) := by ring

theorem cauchy5 (x y z : ℤ) :
    (x + y + z) ^ 5 - x ^ 5 - y ^ 5 - z ^ 5 =
      5 * (x + y) * (y + z) * (z + x) * (x ^ 2 + y ^ 2 + z ^ 2 + x * y + y * z + z * x) := by
  ring

theorem cauchy7 (x y z : ℤ) :
    (x + y + z) ^ 7 - x ^ 7 - y ^ 7 - z ^ 7 =
      7 * (x + y) * (y + z) * (z + x) *
        ((x ^ 2 + y ^ 2 + z ^ 2 + x * y + y * z + z * x) ^ 2 + x * y * z * (x + y + z)) := by
  ring

/-- The cofactor of `x + y` in `x³ + y³`, as a binary quadratic form `A² + 3B²`. -/
theorem form3 (x y : ℤ) : 4 * (x ^ 2 - x * y + y ^ 2) = (2 * x - y) ^ 2 + 3 * y ^ 2 := by ring

/-- The cofactor of `x - y` in `x⁵ - y⁵` as `A² - 5B²` with `A`, `B` *quadratic* in `x, y`. -/
theorem form5 (x y : ℤ) :
    4 * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) =
      (2 * x ^ 2 + x * y + 2 * y ^ 2) ^ 2 - 5 * (x * y) ^ 2 := by ring

/-- The cofactor of `x - y` in `x⁷ - y⁷` as `A² + 7B²` with `A`, `B` *cubic* in `x, y`. -/
theorem form7 (x y : ℤ) :
    4 * (x ^ 6 + x ^ 5 * y + x ^ 4 * y ^ 2 + x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 + x * y ^ 5 + y ^ 6) =
      (2 * x ^ 3 + x ^ 2 * y - x * y ^ 2 - 2 * y ^ 3) ^ 2 + 7 * (x * y * (x + y)) ^ 2 := by ring

end Fermat
