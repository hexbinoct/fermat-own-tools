import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.FLT.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Exponent 7: reduction to one "quartic = square" equation

The idea is to use the symmetry of `x⁷ + y⁷ + z⁷ = 0`. In the symmetric functions
`s = x + y + z`, `p = xy + yz + zx`, `q = xyz` the equation is *quadratic in `q`*, so its
discriminant must be a perfect square. After completing the square this reads

  `7 U² = 7 m⁴ + 42 m² s⁴ − s⁸`,  with `m = x² + y² + z²`,

which forces `7 ∣ s` and then, with `s² = 7k`, the equation `U² = m⁴ + 294 m² k² − 343 k⁴`.
That is an equation of exactly the type Fermat treated for fourth powers.

Proved here: **if** that quartic has no solution with `k ≠ 0` (`Quartic`), **then** Fermat's
Last Theorem holds for the exponent 7. `Quartic` is a hypothesis, not an axiom; proving it by
descent is the remaining work.
-/

namespace Fermat.Seven

/-- The discriminant identity, valid for all integers. -/
theorem key_identity (x y z : ℤ) :
    7 * (4 * (2 * (x + y + z) * (x * y * z) + (x + y + z) ^ 4
          - 3 * (x + y + z) ^ 2 * (x * y + y * z + z * x) + (x * y + y * z + z * x) ^ 2)) ^ 2 =
      7 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 4 + 42 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 * (x + y + z) ^ 4
        - (x + y + z) ^ 8 + 64 * (x + y + z) * (x ^ 7 + y ^ 7 + z ^ 7) := by
  ring

/-- The statement left to prove: a Fermat-type quartic has only its trivial solutions. -/
def Quartic : Prop :=
  ∀ U m k : ℤ, U ^ 2 = m ^ 4 + 294 * m ^ 2 * k ^ 2 - 343 * k ^ 4 → k = 0

theorem prime_seven : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem mul_eq_zero_of_quartic (hQ : Quartic) {x y z : ℤ} (h : x ^ 7 + y ^ 7 + z ^ 7 = 0) :
    x * y * z = 0 := by
  have hid := key_identity x y z
  rw [h, mul_zero, add_zero] at hid
  generalize 4 * (2 * (x + y + z) * (x * y * z) + (x + y + z) ^ 4
    - 3 * (x + y + z) ^ 2 * (x * y + y * z + z * x) + (x * y + y * z + z * x) ^ 2) = U at hid
  generalize x ^ 2 + y ^ 2 + z ^ 2 = m at hid
  -- 7 ∣ x + y + z
  have h7 : (7 : ℤ) ∣ (x + y + z) ^ 8 :=
    ⟨m ^ 4 + 6 * m ^ 2 * (x + y + z) ^ 4 - U ^ 2, by linarith⟩
  obtain ⟨t, ht⟩ := prime_seven.dvd_of_dvd_pow h7
  rw [ht] at hid
  have hq : U ^ 2 = m ^ 4 + 294 * m ^ 2 * (7 * t ^ 2) ^ 2 - 343 * (7 * t ^ 2) ^ 4 := by
    have : (7 : ℤ) * U ^ 2 = 7 * (m ^ 4 + 294 * m ^ 2 * (7 * t ^ 2) ^ 2 - 343 * (7 * t ^ 2) ^ 4) := by
      rw [hid]
      ring
    exact mul_left_cancel₀ (by norm_num) this
  have hk := hQ U m (7 * t ^ 2) hq
  have ht0 : t = 0 := by
    have : t ^ 2 = 0 := by omega
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  -- so x + y + z = 0, and the equation factors
  have hz : z = -x - y := by
    rw [ht0, mul_zero] at ht
    linarith
  have hfac : 7 * (x * y * (x + y) * (x ^ 2 + x * y + y ^ 2) ^ 2) = 0 := by
    rw [hz] at h
    linear_combination -h
  have hfac' : x * y * (x + y) * (x ^ 2 + x * y + y ^ 2) ^ 2 = 0 := by omega
  rcases mul_eq_zero.mp hfac' with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · rw [h2, zero_mul]
    · -- x + y = 0, hence z = 0
      have : z = 0 := by linarith
      rw [this, mul_zero]
  · -- x² + xy + y² = 0 forces x = 0
    have h2 : x ^ 2 + x * y + y ^ 2 = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
    have hx : x = 0 := by
      by_contra hx
      have : 0 < x ^ 2 := by positivity
      nlinarith [sq_nonneg (x + y), sq_nonneg y]
    rw [hx, zero_mul, zero_mul]

/-- **Fermat's Last Theorem for the exponent 7, reduced to one quartic.** -/
theorem fermatLastTheoremFor_seven_of_quartic (hQ : Quartic) : FermatLastTheoremFor 7 := by
  -- Natural numbers read as integers. (Mathlib's `fermatLastTheoremFor_iff_int` proves this
  -- direction by a detour through the rationals, so it is not used.)
  suffices hint : ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 7 + b ^ 7 ≠ c ^ 7 from
    fun a b c ha hb hc h => hint a b c (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hc) (by exact_mod_cast h)
  intro a b c ha hb hc h
  have h0 : a ^ 7 + b ^ 7 + (-c) ^ 7 = 0 := by
    rw [Odd.neg_pow (by decide), h]
    ring
  have := mul_eq_zero_of_quartic hQ h0
  simp [ha, hb, hc] at this

end Fermat.Seven

#print axioms Fermat.Seven.fermatLastTheoremFor_seven_of_quartic
