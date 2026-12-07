import Fermat.Frontier
import Fermat.Zeta11.Eleven

/-!
# The frontier with exponent 11 included

`Fermat/Frontier.lean` holds exponents 3 to 10. This file adds exponent 11, by Kummer's route
carried out on numbers with ten whole-number components (`Fermat/Zeta11/`). With it every
exponent from 3 to 12 is done. The first open exponent is 13.

The proof used here is the second one, `Fermat.Zeta11.fermatLastTheoremEleven'`: the audit
(`tools/Audit.lean`) finds no real numbers and no number fields under it. It does report
polynomials, ideals and remainders as bookkeeping, more than under the statements for 3 to
10, which is why those stay in a file of their own. The first proof, through Mathlib's number
fields, is `Fermat/Eleven/Main.lean`.
-/

namespace Fermat

theorem caseII_eleven : CaseII 11 := Zeta11.caseII_eleven'

/-- Fermat's Last Theorem for every exponent divisible by 3, 4, 5, 7 or 11. -/
theorem fermatLastTheoremFor_of_dvd' {n : ℕ} (h : 3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h | h | h | h | h
  · exact fermatLastTheoremFor_of_dvd (Or.inl h)
  · exact fermatLastTheoremFor_of_dvd (Or.inr (Or.inl h))
  · exact fermatLastTheoremFor_of_dvd (Or.inr (Or.inr (Or.inl h)))
  · exact fermatLastTheoremFor_of_dvd (Or.inr (Or.inr (Or.inr h)))
  · exact FermatLastTheoremFor.mono h Zeta11.fermatLastTheoremEleven'

/-- **Fermat's Last Theorem for every exponent from 3 to 12.** -/
theorem fermatLastTheoremFor_le_twelve {n : ℕ} (h3 : 3 ≤ n) (h12 : n ≤ 12) :
    FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_dvd'
  interval_cases n <;> omega

/-- Case II for a prime from 11 on, given Case II for the primes from 13 on. -/
theorem caseII_of_eleven_le {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p)
    (h : 13 ≤ p → CaseII p) : CaseII p := by
  by_cases h13 : 13 ≤ p
  · exact h h13
  · have hp' : p = 11 := by
      rw [not_le] at h13
      interval_cases p
      · rfl
      · exact absurd hp (by decide)
    subst hp'
    exact caseII_eleven

/-- **The gap, stated exactly.** Fermat's Last Theorem follows from:
Case II for primes `13 ≤ p < 100`, and the full statement for primes `p ≥ 100`. -/
theorem fermatLastTheorem_of_gap_from_thirteen
    (h1 : ∀ p : ℕ, p.Prime → 13 ≤ p → p < 100 → CaseII p)
    (h2 : ∀ p : ℕ, p.Prime → 100 ≤ p → FermatLastTheoremFor p) : FermatLastTheorem :=
  fermatLastTheorem_of_gap_from_eleven
    (fun p hp h11 hlt => caseII_of_eleven_le hp h11 fun h13 => h1 p hp h13 hlt) h2

end Fermat

#print axioms Fermat.fermatLastTheoremFor_le_twelve
#print axioms Fermat.fermatLastTheorem_of_gap_from_thirteen
