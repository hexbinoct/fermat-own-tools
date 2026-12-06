import Fermat.Five.Descent
import Fermat.Seven.Quartic
import Fermat.Eleven.Main

/-!
# The current frontier

Exponents 3, 4 (Mathlib), 5, 7 and 11 (this project) are fully proved, hence every exponent
from 3 to 12 and every multiple of 3, 4, 5, 7 or 11. Exponents 5 and 7 are done with whole
numbers only; 11 is not (see `Fermat/Eleven/Main.lean`). The first open exponent is 13, where
Case I is proved and only Case II is missing.
-/

namespace Fermat

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5 or 7. -/
theorem fermatLastTheoremFor_of_dvd {n : ℕ} (h : 3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h | h | h
  · exact FermatLastTheoremFor.mono h fermatLastTheoremThree
  · exact FermatLastTheoremFor.mono h fermatLastTheoremFour
  · exact FermatLastTheoremFor.mono h Five.fermatLastTheoremFive
  · exact FermatLastTheoremFor.mono h Seven.fermatLastTheoremSeven

/-- **Fermat's Last Theorem for every exponent from 3 to 10.** -/
theorem fermatLastTheoremFor_le_ten {n : ℕ} (h3 : 3 ≤ n) (h10 : n ≤ 10) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd
  interval_cases n <;> omega

theorem caseII_seven : CaseII 7 :=
  fun _ _ _ h _ _ _ _ => Seven.mul_eq_zero_of_quartic Seven.quartic h

/-- **The gap, stated exactly.** Fermat's Last Theorem follows from:
Case II for primes `11 ≤ p < 100`, and the full statement for primes `p ≥ 100`. -/
theorem fermatLastTheorem_of_gap_from_eleven
    (h1 : ∀ p : ℕ, p.Prime → 11 ≤ p → p < 100 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 100 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem := by
  refine fermatLastTheorem_of_gap (fun p hp h5 hlt => ?_) h2
  by_cases h11 : 11 ≤ p
  · exact h1 p hp h11 hlt
  · have hp' : p = 5 ∨ p = 7 := by
      rw [not_le] at h11
      interval_cases p <;> first | omega | (exfalso; revert hp; decide)
    rcases hp' with rfl | rfl
    · exact Five.caseII_five
    · exact caseII_seven

theorem caseII_eleven : CaseII 11 := Eleven.caseII_eleven

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5, 7 or 11. -/
theorem fermatLastTheoremFor_of_dvd' {n : ℕ} (h : 3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h | h | h | h
  · exact fermatLastTheoremFor_of_dvd (Or.inl h)
  · exact fermatLastTheoremFor_of_dvd (Or.inr (Or.inl h))
  · exact fermatLastTheoremFor_of_dvd (Or.inr (Or.inr (Or.inl h)))
  · exact fermatLastTheoremFor_of_dvd (Or.inr (Or.inr (Or.inr h)))
  · exact FermatLastTheoremFor.mono h Eleven.fermatLastTheoremEleven

/-- **Fermat's Last Theorem for every exponent from 3 to 12.** -/
theorem fermatLastTheoremFor_le_twelve {n : ℕ} (h3 : 3 ≤ n) (h12 : n ≤ 12) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd'
  interval_cases n <;> omega

/-- **The gap, stated exactly.** Fermat's Last Theorem follows from:
Case II for primes `13 ≤ p < 100`, and the full statement for primes `p ≥ 100`. -/
theorem fermatLastTheorem_of_gap_from_thirteen
    (h1 : ∀ p : ℕ, p.Prime → 13 ≤ p → p < 100 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 100 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem := by
  refine fermatLastTheorem_of_gap_from_eleven (fun p hp h11 hlt => ?_) h2
  by_cases h13 : 13 ≤ p
  · exact h1 p hp h13 hlt
  · have hp' : p = 11 := by
      rw [not_le] at h13
      interval_cases p
      · rfl
      · exact absurd hp (by decide)
    subst hp'
    exact caseII_eleven

end Fermat

#print axioms Fermat.fermatLastTheoremFor_le_ten
#print axioms Fermat.fermatLastTheorem_of_gap_from_eleven
#print axioms Fermat.fermatLastTheoremFor_le_twelve
#print axioms Fermat.fermatLastTheorem_of_gap_from_thirteen
