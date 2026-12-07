import Fermat.CaseIBelow100
import Fermat.Three.Descent
import Fermat.FermatQuotient
import Fermat.Barriers

/-!
# Scoreboard: what is proved, and exactly what is missing

Stated against Mathlib's official `FermatLastTheorem`.

* exponents 3 and 4 (hence every multiple of them): descent, in Mathlib;
* prime exponents `5 ≤ p < 100`: Case I is proved here by Germain's method, so the theorem for
  those exponents is *equivalent to Case II* (`Fermat.CaseII`);
* everything else is untouched by the elementary methods of this project.
-/

-- Without this, `NoZeroDivisors ℤ` is found through the norm on ℤ, whose values are real
-- numbers, and the proof terms then refer to ℝ for no mathematical reason (`tools/Audit.lean`).
attribute [-instance] NormMulClass.toNoZeroDivisors

namespace Fermat

/-- Case II for the exponent `p`: no solution in which `p` divides one of the three numbers.
This is the part no method in this project reaches. -/
def CaseII (p : ℕ) : Prop :=
  ∀ x y z : ℤ, x ^ p + y ^ p + z ^ p = 0 → IsCoprime x y → IsCoprime y z → IsCoprime z x →
    (p : ℤ) ∣ x * y * z → x * y * z = 0

theorem pairwise_of_isCoprime {p : ℕ} (hp : 0 < p) {x y z : ℤ}
    (h : x ^ p + y ^ p + z ^ p = 0) (hxy : IsCoprime x y) : IsCoprime y z ∧ IsCoprime z x := by
  have hz : z ^ p = -(x ^ p + y ^ p) := by linarith
  have e : ∀ t : ℤ, t * t ^ (p - 1) = t ^ p := fun t => by
    rw [← pow_succ', Nat.sub_add_cancel hp]
  constructor
  · have : IsCoprime y (x ^ p + y * y ^ (p - 1)) := (hxy.symm.pow_right).add_mul_left_right _
    rw [e, ← neg_neg (x ^ p + y ^ p), ← hz] at this
    have this := this.neg_right
    rw [neg_neg] at this
    exact (IsCoprime.pow_right_iff hp).mp this
  · have : IsCoprime x (y ^ p + x * x ^ (p - 1)) := (hxy.pow_right).add_mul_left_right _
    rw [e, add_comm, ← neg_neg (x ^ p + y ^ p), ← hz] at this
    have this := this.neg_right
    rw [neg_neg] at this
    exact ((IsCoprime.pow_right_iff hp).mp this).symm

/-- With an auxiliary prime in hand, Fermat's Last Theorem for `p` is reduced to Case II. -/
theorem fermatLastTheoremFor_of_auxPrime {p q : ℕ} (hp : p.Prime) (hodd : Odd p)
    (aux : AuxPrime p q) (hII : CaseII p) : FermatLastTheoremFor p := by
  rw [fermatLastTheoremFor_iff_int]
  apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
  intro a b c ha hb hc hgcd heq
  have h0 : a ^ p + b ^ p + (-c) ^ p = 0 := by rw [hodd.neg_pow, heq]; ring
  have cab : IsCoprime a b := by
    refine isCoprime_of_prime_dvd (by rintro ⟨rfl, -⟩; exact ha rfl)
      fun r hr hra hrb => hr.not_dvd_one ?_
    have hrc : r ∣ c :=
      hr.dvd_of_dvd_pow (n := p) (heq ▸ dvd_add (dvd_pow hra hp.ne_zero) (dvd_pow hrb hp.ne_zero))
    rw [← hgcd]
    refine Finset.dvd_gcd fun t ht => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  obtain ⟨cbc, cca⟩ := pairwise_of_isCoprime hp.pos h0 cab
  have hdvd := caseI hp hodd aux h0 cab cbc cca
  have := hII a b (-c) h0 cab cbc cca hdvd
  simp [ha, hb, hc] at this

/-- For prime exponents below 100, Fermat's Last Theorem *is* Case II. -/
theorem fermatLastTheoremFor_of_lt_100 {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hlt : p < 100)
    (hII : CaseII p) : FermatLastTheoremFor p := by
  obtain ⟨q, aux⟩ := exists_auxPrime_of_lt_100 hp hodd hlt
  exact fermatLastTheoremFor_of_auxPrime hp hodd aux hII

/-- **The gap, stated exactly.** Fermat's Last Theorem follows from:
Case II for primes `5 ≤ p < 100`, and the full statement for primes `p ≥ 100`. -/
theorem fermatLastTheorem_of_gap
    (h1 : ∀ p : ℕ, p.Prime → 5 ≤ p → p < 100 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 100 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem := by
  apply FermatLastTheorem.of_odd_primes
  intro p hp hodd
  rcases lt_or_ge p 100 with hlt | hge
  · by_cases h5 : 5 ≤ p
    · exact fermatLastTheoremFor_of_lt_100 hp hodd hlt (h1 p hp h5 hlt)
    · have h3 : p = 3 := by
        have := hp.two_le
        rcases hodd with ⟨k, rfl⟩
        omega
      subst h3
      exact Three.fermatLastTheoremThree'
  · exact h2 p hp hge

end Fermat

#print axioms Fermat.fermatLastTheorem_of_gap
#print axioms Fermat.caseI_sq_dvd
#print axioms Fermat.exists_unit_solution_mod
