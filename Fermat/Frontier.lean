import Fermat.Three.Descent
import Fermat.Other.FourMinus
import Fermat.Five.Descent
import Fermat.Seven.Quartic

/-!
# The current frontier

Exponents 3, 4, 5 and 7 are fully proved, all four in this project (3 and 4 are also in
Mathlib; the proofs used here are `Fermat/Three/` and `Fermat/Other/FourMinus.lean`, which stay
inside the whole numbers), hence every exponent from 3 to 10 and every multiple of 3, 4, 5 or 7. The first open exponents are 11 and 13, where
Case I is proved and only Case II is missing.
-/

namespace Fermat

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5 or 7. -/
theorem fermatLastTheoremFor_of_dvd {n : ℕ} (h : 3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h | h | h
  · exact FermatLastTheoremFor.mono h Three.fermatLastTheoremThree'
  · exact FermatLastTheoremFor.mono h Other.fermatLastTheoremFor_four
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

end Fermat

#print axioms Fermat.fermatLastTheoremFor_le_ten
#print axioms Fermat.fermatLastTheorem_of_gap_from_eleven
